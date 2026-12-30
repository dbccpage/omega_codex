import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Approximation.SpreadingOut
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
open scoped Matrix
namespace ArtinAllFields.EF.MC.ParallelDensity.ApproximationAlgebra
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter Topology
open Gal (Mat triangularAlgebraMul opow toMat tri)
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} {M : Mark D S}

section ring
variable {B C : Type} [CommRing B] [CommRing C] [Algebra ℤ_[p] B] [Module.Finite ℤ_[p] B]

theorem p_mem [IsLocalRing B] [IsDomain B] [CharZero B] : (p : B) ∈ maximalIdeal B := by
  have inj : Function.Injective (algebraMap ℤ_[p] B) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra a0
    rw [PadicInt.unitCoeff_spec a0, map_mul, map_pow, map_natCast] at ha
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
      (((PadicInt.unitCoeff a0).isUnit.map (algebraMap ℤ_[p] B)).mul_right_eq_zero.1 ha)
  have loc : IsLocalHom (algebraMap ℤ_[p] B) := RingHom.IsIntegral.isLocalHom
    (algebraMap_isIntegral_iff.2 (Algebra.IsIntegral.of_finite ℤ_[p] B)) inj
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  exact PadicInt.p_nonunit (IsUnit.of_map (algebraMap ℤ_[p] B) _ (by rwa [map_natCast]))

theorem exists_pow_le [IsLocalRing B] [IsNoetherianRing B] :
    ∃ a : ℕ, maximalIdeal B ^ a ≤ Ideal.span {(p : B)} := by
  refine Ideal.exists_pow_le_of_le_radical_of_fg ?_ (IsNoetherian.noetherian _)
  rw [Ideal.radical_eq_sInf]
  refine le_sInf fun P ⟨hP, pr⟩ => ?_
  have : Algebra.IsIntegral ℤ_[p] B := Algebra.IsIntegral.of_finite ℤ_[p] B
  have pc : (p : ℤ_[p]) ∈ P.comap (algebraMap ℤ_[p] B) := by
    rw [Ideal.mem_comap, map_natCast]; exact hP (Ideal.subset_span rfl)
  have cm : (P.comap (algebraMap ℤ_[p] B)).IsMaximal := by
    have le : maximalIdeal ℤ_[p] ≤ P.comap (algebraMap ℤ_[p] B) := by
      rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_le]; simpa using pc
    have := (maximalIdeal.isMaximal ℤ_[p]).eq_of_le (Ideal.IsPrime.comap _).ne_top le
    rw [← this]; exact maximalIdeal.isMaximal _
  have := CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap P cm
  exact (IsLocalRing.eq_maximalIdeal this).ge

theorem exists_dvd_pow [IsDomain B] {a : B} (ha : a ≠ 0) : ∃ c : ℕ, a ∣ (p : B) ^ c := by
  have : Algebra.IsIntegral ℤ_[p] B := Algebra.IsIntegral.of_finite ℤ_[p] B
  obtain ⟨r, r0, hr⟩ := (Algebra.IsIntegral.isIntegral (R := ℤ_[p]) a).isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero ha)
  refine ⟨r.valuation, hr.trans (Dvd.intro (algebraMap ℤ_[p] B ↑(PadicInt.unitCoeff r0)⁻¹) ?_)⟩
  conv_lhs => arg 1; rw [PadicInt.unitCoeff_spec r0]
  rw [← map_mul, mul_comm, ← mul_assoc, Units.inv_mul, one_mul, map_pow, map_natCast]

open Classical in
def fac (a a' : B) : B := if h : a ∣ a' then h.choose else 1

include p in
theorem eventually_fac [IsLocalRing B] [IsNoetherianRing B] [IsDomain B] [CharZero B] {a : B} (ha : a ≠ 0) {a' : ℕ → B}
    (h : Conv a' a) (r : ℕ) : ∀ᶠ m in NatHyperfilter, a' m = a * fac a (a' m) ∧ fac a (a' m) - 1 ∈ maximalIdeal B ^ r := by
  obtain ⟨c, d, hd⟩ := exists_dvd_pow (p := p) ha
  obtain ⟨a₀, ha₀⟩ := exists_pow_le (p := p) (B := B)
  filter_upwards [h (a₀ * c + r)] with m hm
  have hm' : a' m - a ∈ Ideal.span {(p : B) ^ c} * maximalIdeal B ^ r := by
    rw [pow_add, pow_mul] at hm
    rw [← Ideal.span_singleton_pow]
    exact Ideal.mul_mono (Ideal.pow_right_mono ha₀ c) le_rfl hm
  obtain ⟨x, hx, ex⟩ := Ideal.mem_span_singleton_mul.1 hm'
  rw [hd, mul_assoc] at ex
  have dv : a ∣ a' m := ⟨1 + d * x, by linear_combination -ex⟩
  have e : a' m = a * fac a (a' m) := by rw [fac, dif_pos dv]; exact dv.choose_spec
  refine ⟨e, ?_⟩
  have : fac a (a' m) - 1 = d * x := mul_left_cancel₀ ha (by linear_combination -ex - e)
  rw [this]
  exact Ideal.mul_mem_left _ _ hx

end ring

section map
variable {B C : Type} [CommRing B] [CommRing C] [IsCNL B] [IsCNL C] (f : B →+* C) [IsLocalHom f]
include f

theorem map_mem_pow {r : ℕ} {a : B} (h : a ∈ maximalIdeal B ^ r) : f a ∈ maximalIdeal C ^ r := by
  have : (maximalIdeal B ^ r).map f ≤ maximalIdeal C ^ r := by
    rw [Ideal.map_pow]; exact Ideal.pow_right_mono (((local_hom_TFAE f).out 1 3).1 ‹_›) _
  exact this (Ideal.mem_map_of_mem f h)

theorem cong_map {r : ℕ} {y z : Mat n B} (h : Cong r y z) : Cong r (y.map f) (z.map f) := fun i k => by
  simpa only [Matrix.map_apply, map_sub] using map_mem_pow f (h i k)

theorem near_map {y : Mat n B} (h : Near y) : Near (y.map f) := fun i k => by
  have := map_mem_pow f (r := 1) (by rw [pow_one]; exact h i k)
  rw [pow_one, Matrix.sub_apply, map_sub] at this
  rcases eq_or_ne i k with rfl | ne
  · simpa using this
  · simpa [Matrix.one_apply_ne ne] using this

theorem isRep_map {E : ImagQuad p} {K : Subgroup (𝔾 p)} {T : Set (Place p)} {Z : Rep p n B} (h : IsRep E K T Z) :
    IsRep E K T (Z.map f) := by
  classical
  refine ⟨fun j => ?_, fun g hg => near_map f (h.x_mem g hg), fun w hw => near_map f (h.j_mem w hw),
    fun g hg a ha => ?_, fun i k => ?_, fun w hw g hg => ?_, fun w hw g hg => ?_, fun w hw g hg fo i => ?_⟩
  · have := map_mem_pow f (r := 1) (by rw [pow_one]; exact h.t_mem j)
    rwa [pow_one] at this
  · show (Z.x (g * a)).map f = _
    rw [h.mul g hg a ha, Gal.map_orderMul]; rfl
  · rw [isCont_iff]
    intro r a
    filter_upwards [isCont_iff.1 (h.cont i k) r a] with b hb
    simpa only [Rep.map_x, Matrix.map_apply, map_sub] using map_mem_pow f hb
  · show (Z.x g).map f = 1
    rw [h.unr w hw g hg]; simp
  · obtain ⟨b, hb, e, d⟩ := h.flag w hw g hg
    refine ⟨b.map f, Gal.mem_tri.2 fun i k o => by simp [Gal.mem_tri.1 hb i k o], ?_, fun gD i => ?_⟩
    · show triangularAlgebraMul (f ∘ Z.t) ((Z.x g).map f) ((Z.j w).map f) = triangularAlgebraMul (f ∘ Z.t) ((Z.j (g • w)).map f) (b.map f)
      rw [← Gal.map_orderMul, ← Gal.map_orderMul, e]
    · simp [d gD i]
  · simp [h.tors w hw g hg fo i]

variable [Algebra ℤ_[p] B] [Algebra ℤ_[p] C]

omit [IsCNL B] [IsCNL C] [IsLocalHom f] in
theorem isAlg_map [IsCNL B] [IsCNL C] {E : ImagQuad p} {K : Subgroup (𝔾 p)} {a : ℕ} {Z : Rep p n B}
    (hf : ∀ c, f (algebraMap ℤ_[p] B c) = algebraMap ℤ_[p] C c) (h : IsAlg E K a Z) : IsAlg E K a (Z.map f) := by
  classical
  refine fun w g hg => ⟨fun hw => ?_, fun hw i => ?_⟩
  · show (Z.x (g ^ p ^ a)).map f = 1
    rw [(h w g hg).1 hw]; simp
  · have := congrArg f ((h w g hg).2 hw i)
    rwa [map_pow, map_mul, map_one, hf] at this

end map

variable {O : Type} [CommRing O] [IsCNL O] {z : Rep p n O} {Y : ParallelSolutionData M n O}

open Classical in
def bw (Y : ParallelSolutionData M n O) (z : Rep p n O) (w : Place p) : Mat n O :=
  if hw : w ∈ pPlaces p then triangularAlgebraMul Y.t (oinv Y.t (frm Y (dir M hw))) (z.j w) else 1

theorem near_bw_and_bw_mem_tri (hz : IsRep D.E D.K.G S.set z) (hY : Y.AtLim) (fr : Frames Y z) {w : Place p} (hw : w ∈ pPlaces p) :
    Near (bw Y z w) ∧ bw Y z w ∈ tri n O (dir M hw).up := by
  simp only [bw, dif_pos hw]
  refine ⟨near_omul_of_near (near_oinv_of_near (near_frm hY _)) (hz.j_mem w hw), ?_⟩
  have ae := (dir M hw).eq
  set a := dir M hw
  have nU : Near (triangularAlgebraMul Y.t (Y.x a.g) (Y.j a.i)) := near_omul_of_near (hY.near _ a.hg) (hY.j_near _)
  cases hup : a.up
  · have hd := fr.down a.i a.g a.hg
    rw [hup] at ae
    have e' : complexConjugation p • a.g • M.w a.i = w := ae.symm
    rw [e'] at hd
    have : oinv Y.t (frm Y a) = (triangularAlgebraMul Y.t (Y.x a.g) (Y.j a.i))ᵀ := by
      simp only [frm, hup, twist, Bool.false_eq_true, ↓reduceIte]
      rw [oinv_transpose_of_near (near_oinv_of_near nU), oinv_eq_of_omul_left_eq_one (near_oinv_of_near nU) (omul_oinv_eq_one_of_near nU)]
    rw [this]
    have := tri_transpose hd
    rwa [Gal.orderMul_transpose, Matrix.transpose_transpose] at this
  · obtain ⟨b, hb, eb⟩ := fr.up a.i a.g a.hg
    rw [hup] at ae
    have e' : a.g • M.w a.i = w := (ae.trans (one_smul _ _)).symm
    rw [e'] at eb
    rw [eb, frm, hup]
    simp only [twist, ↓reduceIte]
    rw [omul_omul_cancel_left (oinv_omul_eq_one_of_near nU)]
    exact hb

variable {Y' : ParallelSolutionData M n O} {μ : Fin n → O} {r : ℕ}

theorem x_cong (hμ : ∀ j, μ j - 1 ∈ maximalIdeal O ^ r) {y y' : Mat n O} (h : Cong r y y') : Cong r (toMat μ y) y' := by
  rw [cong_iff] at *
  have : (Ideal.Quotient.mk (maximalIdeal O ^ r)) ∘ μ = 1 := funext fun j => by
    show Ideal.Quotient.mk _ (μ j) = 1
    rw [← map_one (Ideal.Quotient.mk (maximalIdeal O ^ r)), Ideal.Quotient.eq]; exact hμ j
  rw [Gal.map_toMat, this, toMat_one_left, h]

theorem j_cong (hY : Y.AtLim) {m : ℕ} (hY' : Y'.AtStage m)
    (hμ : ∀ j, μ j - 1 ∈ maximalIdeal O ^ r) (ht : ∀ j, Y'.t j - Y.t j ∈ maximalIdeal O ^ r) {w : Place p}
    (hw : w ∈ pPlaces p) (hx : Cong r (Y'.x (dir M hw).g) (Y.x (dir M hw).g))
    (hj : Cong r (Y'.j (dir M hw).i) (Y.j (dir M hw).i)) :
    Cong r ((spread z.t μ Y' (bw Y z)).j w) (z.j w) := by
  simp only [spread, dif_pos hw]
  refine x_cong hμ ?_
  set a := dir M hw
  set q := Ideal.Quotient.mk (maximalIdeal O ^ r)
  have et : q ∘ Y'.t = q ∘ Y.t := funext fun j => Ideal.Quotient.eq.2 (ht j)
  have e : (frm Y' a).map q = (frm Y a).map q := by
    rw [frm, frm, map_twist q _ (near_omul_of_near (hY'.near _ a.hg) (hY'.j_near _)),
      map_twist q _ (near_omul_of_near (hY.near _ a.hg) (hY.j_near _)), et, Gal.map_orderMul, Gal.map_orderMul, et,
      cong_iff.1 hx, cong_iff.1 hj]
  rw [cong_iff, Gal.map_orderMul, et, e, ← Gal.map_orderMul]
  simp only [bw, dif_pos hw]
  rw [omul_omul_cancel_left (omul_oinv_eq_one_of_near (near_frm hY _))]

theorem limit {O' : Type} [IsDomain O] [CharZero O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] [PComplete p O] [Finite (ResidueField O)]
    [CommRing O'] [IsCNL O'] [IsDomain O'] [CharZero O'] [Algebra ℤ_[p] O'] [Module.Finite ℤ_[p] O'] (ι : O →ₐ[ℤ_[p]] O') [IsLocalHom ι]
    (hz : IsRep D.E D.K.G S.set z) (st : Stout D (z.map ι)) (t0 : ∀ j, z.t j ≠ 0) (hY : Y.AtLim) (fr : Frames Y z)
    {Y' : ℕ → ParallelSolutionData M n O} {e : ℕ} (h : ∀ᶠ m in NatHyperfilter, (Y' m).AtStage m ∧ (∀ u i, (Y' m).wt u i ^ p ^ e = 1) ∧ ∀ v, opow (Y' m).t ((Y' m).x (ofAbsGaloisRat p (M.τ v m))) (p ^ e) = 1)
    (t : ∀ j, Conv (fun m => (Y' m).t j) (Y.t j)) (j : ∀ v i k, Conv (fun m => (Y' m).j v i k) (Y.j v i k))
    (x : ∀ s, ofSeq p s ∈ D.k → ∀ i k, Conv (fun m => (Y' m).x (ofAbsGaloisRat p (s m)) i k) (Y.x (ofSeq p s) i k)) :
    ∃ Z : ℕ → Rep p n O, IsApprox S (z.map ι) M.lev fun m => (Z m).map ι := by
  classical
  let f : O →+* O' := ι.toRingHom
  have : IsLocalHom f := ⟨fun a ha => IsLocalHom.map_nonunit (f := ι) a ha⟩
  let μ : ℕ → Fin n → O := fun m j => fac (z.t j) ((Y' m).t j)
  let Z : ℕ → Rep p n O := fun m => spread z.t (μ m) (Y' m) (bw Y z)
  have et : Y.t = z.t := fr.t.symm
  have hfac : ∀ r, ∀ᶠ m in NatHyperfilter, ∀ j, (Y' m).t j = z.t j * μ m j ∧ μ m j - 1 ∈ maximalIdeal O ^ r := fun r =>
    eventually_all.2 fun j => eventually_fac (p := p) (t0 j) (et ▸ t j) r
  have hxs : ∀ s, ofSeq p s ∈ D.k → ∀ r, ∀ᶠ m in NatHyperfilter, Cong r ((Y' m).x (ofAbsGaloisRat p (s m))) (Y.x (ofSeq p s)) := fun s hs r =>
    eventually_all.2 fun i => eventually_all.2 fun k => x s hs i k r
  have hxz : ∀ s, ofSeq p s ∈ D.K.G → ∀ r, ∀ᶠ m in NatHyperfilter, Cong r ((Z m).x (ofAbsGaloisRat p (s m))) (z.x (ofSeq p s)) := fun s hs r => by
    filter_upwards [hfac r, hxs s (D.K_le_k hs) r] with m hm hx
    rw [fr.x]
    exact x_cong (fun j => (hm j).2) hx
  have hrep : ∀ᶠ m in NatHyperfilter, IsRep D.E D.K.G (M.lev m).set (Z m) ∧ IsAlg D.E D.K.G e (Z m) := by
    have hpr : ∀ᶠ m in NatHyperfilter, ∀ i, IsPair D.k (.ofQ p (M.q i m)) (p ^ 0) (ofAbsGaloisRat p (M.τ i m)) (ofAbsGaloisRat p (M.φ i m)) :=
      eventually_all.2 fun i => M.pairs i 0
    filter_upwards [h, hfac 1, hpr] with m ⟨hs, hwt, hτ⟩ hf hp
    have ht : (Y' m).t = z.t * μ m := funext fun j => (hf j).1
    refine ⟨isRep hs ht hz.t_mem fun w hw => near_bw_and_bw_mem_tri hz hY fr hw, fun w g hg => ⟨fun hw => ?_, fun hw i => ?_⟩⟩
    · have hk : g ∈ D.k := D.K_le_k hg.2
      show toMat (μ m) ((Y' m).x (g ^ p ^ e)) = 1
      suffices (Y' m).x (g ^ p ^ e) = 1 by rw [this, Gal.toMat_one]
      by_cases hl : w ∈ (M.lev m).set
      · rw [M.lev_set] at hl
        rcases hl with hl | hl
        · exact absurd hl hw
        · obtain ⟨i, f, hf', rfl⟩ := Set.mem_iUnion.1 hl
          exact tame_char hs p_mem (hp i).inertia (hτ i) hf' ⟨hg.1, hk⟩
      · exact hs.unr w hl _ ⟨pow_mem hg.1 _, pow_mem hk _⟩
    · exact isAlg_wild hs p_mem hwt hw hg i
  obtain ⟨s₀, e₀, hst⟩ := st
  have near_s : ∀ g ∈ s₀, ∃ s, ofSeq p s ∈ D.K.G ∧ Cong e₀ ((z.map ι).x (ofSeq p s)) ((z.map ι).x g) := by
    intro g _
    have c := (isRep_map f hz).cont
    have ev : ∀ᶠ a : D.K.G in 𝓝 g, Cong e₀ ((z.map ι).x a) ((z.map ι).x g) :=
      eventually_all.2 fun i => eventually_all.2 fun k => isCont_iff.1 (c i k) e₀ g
    obtain ⟨V, hV, oV, gV⟩ := eventually_nhds_iff.1 ev
    have oK : IsOpen (D.K.G : Set (𝔾 p)) := D.K.K.isOpen
    have oV' : IsOpen (Subtype.val '' V : Set (𝔾 p)) := oK.isOpenMap_subtype_val _ oV
    obtain ⟨s, hs⟩ := (denseRange_ofSeq p).exists_mem_open oV' ⟨g, g, gV, rfl⟩
    obtain ⟨a, aV, ea⟩ := hs
    exact ⟨s, ea ▸ a.2, by rw [← ea]; exact hV a aV⟩
  choose s hsK hsC using near_s
  have hspan : ∀ᶠ m in NatHyperfilter, ∀ g : s₀, Cong e₀ (((Z m).map ι).x (ofAbsGaloisRat p (s g g.2 m))) ((z.map ι).x g) :=
    eventually_all.2 fun g => by
      filter_upwards [hxz (s g g.2) (hsK g g.2) e₀] with m hm
      intro i k
      have := add_mem (cong_map f hm i k) (hsC g g.2 i k)
      simpa [f] using this
  have hK : ∀ᶠ m in NatHyperfilter, ∀ g : s₀, ofAbsGaloisRat p (s g g.2 m) ∈ D.K.G :=
    eventually_all.2 fun g => by
      have o : IsOpen (D.K.G.comap (ofAbsGaloisRat p) : Set GQ) := FixedSeq.isOpen_comap (K := D.K.K) D.fixed_K
      have m₀ := (FixedSeq.ofAbsGaloisRat_mem (H := D.K.G) D.fixed_K).2 (hsK g g.2)
      rw [toAbsGaloisRat_ofSeq] at m₀
      exact (tendsto_ultralimit (s g g.2)).eventually (o.mem_nhds m₀)
  refine ⟨Z, ⟨M.stages, ?_, ⟨e, ?_⟩, fun m => rfl, fun s' hs' r => ?_, fun w hw hstd r => ?_⟩⟩
  · filter_upwards [hrep, hspan, hK] with m ⟨hr, ha⟩ hsp hk
    have hr' := isRep_map f hr
    have ha' := isAlg_map f (fun c => ι.commutes c) ha
    refine
      { toIsRep := hr'
        finite := inferInstance
        flat := mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
        field := D.fixed_K
        f1 := D.f1
        fixed := fun w hw => ?_
        t_dvd := fun j => ?_
        alg := ⟨e, ha'⟩
        spans := ?_ }
    · have hw' : w ∈ (M.lev m).set := hw
      rw [M.lev_set] at hw'
      rcases hw' with hw' | hw'
      · exact ⟨p, hw'⟩
      · obtain ⟨i, f, -, rfl⟩ := Set.mem_iUnion.1 hw'
        exact ⟨(M.q i m).char, by rw [Place.char_smul, Place.ofQ, Place.char_ofSeq]; rfl⟩
    · obtain ⟨c, hc⟩ := exists_dvd_pow (p := p) (t0 j)
      refine ⟨c, ?_⟩
      have := map_dvd f hc
      rwa [map_pow, map_natCast] at this
    · exact hst ((Z m).map ι) _ e hr' rfl ha' fun g hg => ⟨_, hk ⟨g, hg⟩, hsp ⟨g, hg⟩⟩
  · filter_upwards [hrep] with m hm
    exact isAlg_map f (fun c => ι.commutes c) hm.2
  · filter_upwards [hxz s' hs' r] with m hm
    exact fun i k => cong_map f hm i k
  · obtain ⟨γ, hγ⟩ := (dir M hw).std hstd
    have hk : ofSeq p (fun _ => γ) ∈ D.k := by
      have := (dir M hw).hg
      rwa [← hγ] at this
    have ht : ∀ᶠ m in NatHyperfilter, ∀ i, (Y' m).t i - Y.t i ∈ maximalIdeal O ^ r := eventually_all.2 fun i => t i r
    have hj : ∀ᶠ m in NatHyperfilter, Cong r ((Y' m).j (dir M hw).i) (Y.j (dir M hw).i) :=
      eventually_all.2 fun i => eventually_all.2 fun k => j _ i k r
    filter_upwards [h, hfac r, ht, hj, hxs _ hk r] with m ⟨hs, _, _⟩ hm htm hjm hxm
    refine fun i k => cong_map f (j_cong hY hs (fun i => (hm i).2) htm hw ?_ hjm) i k
    rw [← hγ]
    exact hxm

end ArtinAllFields.EF.MC.ParallelDensity.ApproximationAlgebra
