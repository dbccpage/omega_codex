import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Annihilation
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RetractionNonvanishing.UniversalTwist
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RetractionNonvanishing.PushforwardContinuity
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RetractionNonvanishing.KrullClosedness
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RetractionNonvanishing.Translates
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RetractionNonvanishing.LevelChangeAndTwist
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RetractionZeroLocus.MonoC
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing ArtinAllFields.EF.MC
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K}
  {𝒯 : Torus u.K} {t : Bool} {R ν : Type} [CommRing R] [IsCNL R] [PComplete p R] [Fintype ν] [DecidableEq ν]
  {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}

def scal (a : ℤ_[p]) : Multiplicative ℤ_[p] →ₜ* Multiplicative ℤ_[p] where
  toFun z := .ofAdd (a * z.toAdd)
  map_one' := by simp
  map_mul' z w := by rw [toAdd_mul, mul_add, ofAdd_add]
  continuous_toFun := continuous_ofAdd.comp (continuous_const.mul continuous_toAdd)

omit [Fact (7 ≤ p)] in
theorem scal_apply (a : ℤ_[p]) (z : Multiplicative ℤ_[p]) : scal a z = .ofAdd (a * z.toAdd) := rfl

omit [Fact (7 ≤ p)] in
theorem isDiff_comp (ψ : Multiplicative ℤ_[p] →ₜ* 𝒯.G) (hψ : ∀ z, 𝒯.d (ψ z) = 1) {γ : T.LevelClassGroup →ₜ* Multiplicative ℤ_[p]}
    (hγ : Tame X.set S.set γ) : DenseH.IsDiff 𝒯 X S (ψ.comp γ) where
  here g := by
    have : γ (T.toCl (B.loc F.K u.emb g)) = 1 :=
      hγ.triv _ (X.isLevel.pPlaces_subset (B.place_mem _)) _ (Annihilation.loc_mem_D u g)
    simp [this]
  away := ⟨fun w hw g hg => by simp [hγ.triv w hw.1 g hg], fun _ h => h.elim⟩
  tame := ⟨fun _ h => h.elim, fun w hw g hg => by simp [hγ.unr w hw.1 g hg]⟩
  d _ := hψ _

omit [Fact (7 ≤ p)] in
theorem d_line {e : Multiplicative ℤ_[p] →ₜ* 𝒯.G} (he : 𝒯.d (e (.ofAdd 1)) = 1) (N : ℕ) (a : ℤ_[p]) (z : Multiplicative ℤ_[p]) :
    𝒯.d (((e.comp (scal a)) ^ (p ^ N)) z) = 1 := by
  rw [ContinuousMonoidHom.pow_apply, map_pow, ContinuousMonoidHom.comp_toFun, DenseH.d_eq_one e he, one_pow]

omit [Fact (7 ≤ p)] in
theorem ball {U : Set (TameUnramifiedRetraction 𝒯 X S T)} (hU : IsOpen U) {r₁ : TameUnramifiedRetraction 𝒯 X S T} (h₁ : r₁ ∈ U)
    (e : Multiplicative ℤ_[p] →ₜ* 𝒯.G) (γ : T.LevelClassGroup →ₜ* Multiplicative ℤ_[p])
    (hD : ∀ (N : ℕ) (a : ℤ_[p]), DenseH.IsDiff 𝒯 X S (((e.comp (scal a)) ^ (p ^ N)).comp γ)) :
    ∃ N : ℕ, ∀ a : ℤ_[p], DenseH.mulDiff r₁ _ (hD N a) ∈ U := by
  obtain ⟨W, hW, rfl⟩ := DenseH.isInducing_val.isOpen_iff.1 hU
  have m : Continuous fun f : T.LevelClassGroup → 𝒯.G => (⇑r₁.1.φ) * f := continuous_const.mul continuous_id
  have : (fun f : T.LevelClassGroup → 𝒯.G => (⇑r₁.1.φ) * f) ⁻¹' W ∈ 𝓝 (1 : T.LevelClassGroup → 𝒯.G) :=
    m.continuousAt.preimage_mem_nhds (by simpa using hW.mem_nhds h₁)
  rw [nhds_pi, Filter.mem_pi] at this
  obtain ⟨I, hI, t, ht, sub⟩ := this
  have hV : (⋂ i ∈ I, t i) ∈ 𝓝 (1 : 𝒯.G) := (Filter.biInter_mem hI).2 fun i _ => ht i
  obtain ⟨N, hN⟩ := DenseH.exists_small e hV
  refine ⟨N, fun a => ?_⟩
  show (⇑(DenseH.mulDiff r₁ _ (hD N a)).1.φ) ∈ W
  rw [DenseH.mulDiff_φ]
  have : (⇑(((e.comp (scal a)) ^ (p ^ N)).comp γ) : T.LevelClassGroup → 𝒯.G) ∈ (fun f : T.LevelClassGroup → 𝒯.G => (⇑r₁.1.φ) * f) ⁻¹' W :=
    sub fun i hi => by
      show ((e.comp (scal a)) ^ (p ^ N)) (γ i) ∈ t i
      rw [ContinuousMonoidHom.pow_apply]
      exact Set.mem_iInter₂.1 (hN (scal a (γ i))) i hi
  have co : (⇑(r₁.1.φ * ((e.comp (scal a)) ^ (p ^ N)).comp γ) : T.LevelClassGroup → 𝒯.G) =
      ⇑r₁.1.φ * ⇑(((e.comp (scal a)) ^ (p ^ N)).comp γ) := funext (ContinuousMonoidHom.mul_apply _ _)
  rw [co]; exact this

theorem isClosed_zero {Bq : Type} [CommRing Bq] (Fb : 𝕀 R 𝒯.G →+* Bq) {κ : Type} (s : Finset κ) (a : κ → Bq)
    (l : κ → 𝕀 R T.LevelClassGroup) :
    IsClosed {r : TameUnramifiedRetraction 𝒯 X S T | ∑ g ∈ s, a g * Fb (Det.pu (PowerSeries R) r.1.φ (l g)) = 0} := by
  have hs : ∀ r : TameUnramifiedRetraction 𝒯 X S T, ∑ g ∈ s, a g * Fb (Det.pu (PowerSeries R) r.1.φ (l g)) =
      ∑ k : Fin s.card, a (s.equivFin.symm k) * Fb (Det.pu (PowerSeries R) r.1.φ (l (s.equivFin.symm k))) := fun r => by
    rw [← Finset.sum_coe_sort]
    exact Fintype.sum_equiv s.equivFin _ _ (fun i => by simp)
  simp only [hs]
  exact isClosed_sum_eq_zero Fb (fun k => a (s.equivFin.symm k))
    (fun k (r : TameUnramifiedRetraction 𝒯 X S T) => Det.pu (PowerSeries R) r.1.φ (l (s.equivFin.symm k)))
    (fun k r n => ContPush.eventually_pushforward_sub_mem_uRetr _ n r)

theorem eval_det {Λ Bq : Type} [CommRing Λ] [CommRing Bq] (Fb : Λ →+* Bq) (M : Matrix ν ν Λ) (lam : Λ) :
    Polynomial.eval (Fb lam) (Matrix.det (1 - (Polynomial.X : Polynomial Bq) • M.map (fun y => Polynomial.C (Fb y)))) =
      Fb (Matrix.det (1 - lam • M)) := by
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det, RingHom.map_det]
  congr 1
  ext i k
  by_cases hik : i = k <;> simp [hik, Matrix.one_apply] <;> ring


omit [Fact (7 ≤ p)] in
theorem rep_mulDiff (x : MatRep F.G ν R) (r : TameUnramifiedRetraction 𝒯 X S T) {e : Multiplicative ℤ_[p] →ₜ* 𝒯.G}
    (he : 𝒯.d (e (.ofAdd 1)) = 1) (N : ℕ) (a : ℤ_[p]) {γ : T.LevelClassGroup →ₜ* Multiplicative ℤ_[p]} (hγ : Tame X.set S.set γ)
    (l : X ≤ S) (hD : DenseH.IsDiff 𝒯 X S (((e.comp (scal a)) ^ (p ^ N)).comp γ)) (g : F.G) :
    (DenseH.mulDiff r _ hD).1.rep x g =
      (Iwasawa.of (PowerSeries R) (((e.comp (scal a)) ^ (p ^ N)) (γ (T.toCl g))) : 𝕀 R 𝒯.G) • r.1.rep x g := by
  have hγ' : Tame X.set X.set γ := ⟨hγ.triv, fun w hw => hγ.unr w (l hw)⟩
  have hu : B.place u.emb ∈ X.set := X.isLevel.pPlaces_subset (B.place_mem _)
  have e1 : (DenseH.mulDiff r _ hD).1 = FamilySpecialization.tw r.1 γ hγ' hu ((e.comp (scal a)) ^ (p ^ N)) := rfl
  rw [e1, FamilySpecialization.rep_tw x r.1 γ hγ' hu _ (d_line he N a _)]
  rfl

omit [Fact (7 ≤ p)] in
theorem dense_eul {Bq : Type} [CommRing Bq] [IsDomain Bq] (Fb : 𝕀 R 𝒯.G →+* Bq) (x : MatRep F.G ν R) (l : X ≤ S)
    {γ₀ : 𝒯.G} (hd₀ : 𝒯.d γ₀ = 1) (hγ₀ : ∀ n : ℕ, 0 < n → Fb (Iwasawa.of (PowerSeries R) γ₀) ^ n ≠ 1)
    {g₀ : F.G} (hg : T.toCl g₀ ∉ tameKer X.set S.set T)
    {W : Set (TameUnramifiedRetraction 𝒯 X S T)} (hW : IsOpen W) (ne : W.Nonempty) :
    ∃ r ∈ W, Fb (1 - r.1.rep x g₀).det ≠ 0 := by
  obtain ⟨r₁, h₁⟩ := ne
  by_contra hcon
  push Not at hcon
  obtain ⟨γ, hγ, hγv⟩ : ∃ γ : T.LevelClassGroup →ₜ* Multiplicative ℤ_[p], Tame X.set S.set γ ∧ γ (T.toCl g₀) ≠ 1 := by
    by_contra hh
    push Not at hh
    exact hg (Subgroup.mem_iInf.2 fun γ => Subgroup.mem_iInf.2 fun hγ => (MonoidHom.mem_ker).2 (hh γ hγ))
  obtain ⟨e, he₀⟩ := IsFiniteZpModule.exists_zpow (p := p) γ₀
  have he : 𝒯.d (e (.ofAdd 1)) = 1 := by rw [he₀]; exact hd₀
  have hD : ∀ (N : ℕ) (a : ℤ_[p]), DenseH.IsDiff 𝒯 X S (((e.comp (scal a)) ^ (p ^ N)).comp γ) :=
    fun N a => isDiff_comp _ (d_line he N a) hγ
  obtain ⟨N, hN⟩ := ball hW h₁ e γ hD
  set b : ℤ_[p] := (γ (T.toCl g₀)).toAdd with hb_def
  have hb : b ≠ 0 := fun h0 => hγv (by rw [← ofAdd_toAdd (γ (T.toCl g₀)), ← hb_def, h0, ofAdd_zero])
  set K : ℕ := p ^ b.valuation * p ^ N with hK_def
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hK : 0 < K := Nat.mul_pos (pow_pos hp0 _) (pow_pos hp0 _)
  set M := r₁.1.rep x g₀
  set q := Matrix.det (1 - (Polynomial.X : Polynomial Bq) • M.map (fun y => Polynomial.C (Fb y)))
  have hq0 : q ≠ 0 := by
    intro h0
    have : Polynomial.eval (Fb 0) q = Fb (1 - (0 : 𝕀 R 𝒯.G) • M).det := eval_det Fb M 0
    rw [h0, Polynomial.eval_zero, zero_smul, sub_zero, Matrix.det_one, map_one] at this
    exact zero_ne_one this
  set z := Fb (Iwasawa.of (PowerSeries R) γ₀)
  have root : ∀ m : ℕ, q.IsRoot (z ^ ((m + 1) * K)) := by
    intro m
    set a : ℤ_[p] := ((m + 1 : ℕ) : ℤ_[p]) * ↑(PadicInt.unitCoeff hb)⁻¹ with ha_def
    have hmem := hcon _ (hN a)
    rw [rep_mulDiff x r₁ he N a hγ l (hD N a) g₀] at hmem
    have hab : a * b = (((m + 1) * p ^ b.valuation : ℕ) : ℤ_[p]) := by
      have hs := PadicInt.unitCoeff_spec hb
      calc a * b = ((m + 1 : ℕ) : ℤ_[p]) * (↑(PadicInt.unitCoeff hb)⁻¹ * (↑(PadicInt.unitCoeff hb) * (p : ℤ_[p]) ^ b.valuation)) := by
            rw [← hs, ha_def]; ring
        _ = (((m + 1) * p ^ b.valuation : ℕ) : ℤ_[p]) := by
            rw [← mul_assoc (↑(PadicInt.unitCoeff hb)⁻¹ : ℤ_[p]), Units.inv_mul, one_mul]; push_cast; ring
    have hval : ((e.comp (scal a)) ^ (p ^ N)) (γ (T.toCl g₀)) = γ₀ ^ ((m + 1) * K) := by
      rw [ContinuousMonoidHom.pow_apply, ContinuousMonoidHom.comp_toFun, scal_apply, ← hb_def, hab,
        show (Multiplicative.ofAdd (((m + 1) * p ^ b.valuation : ℕ) : ℤ_[p])) =
          (Multiplicative.ofAdd 1) ^ ((m + 1) * p ^ b.valuation) by rw [← ofAdd_nsmul, nsmul_one],
        map_pow, he₀, ← pow_mul, hK_def, mul_assoc]
    rw [Polynomial.IsRoot.def, show z ^ ((m + 1) * K) =
      Fb (Iwasawa.of (PowerSeries R) (((e.comp (scal a)) ^ (p ^ N)) (γ (T.toCl g₀)))) by rw [hval, map_pow, map_pow], eval_det]
    exact hmem
  have inj : Function.Injective fun m : ℕ => z ^ ((m + 1) * K) := by
    have hzu : IsUnit z := (Iwasawa.univChar (PowerSeries R) 𝒯.G γ₀).isUnit.map Fb
    have nf : ¬ IsOfFinOrder hzu.unit := by
      rw [isOfFinOrder_iff_pow_eq_one]
      rintro ⟨n, hn, h1⟩
      exact hγ₀ n hn (by simpa using congrArg Units.val h1)
    have i1 := injective_pow_iff_not_isOfFinOrder.2 nf
    intro m m' hmm
    have h2 : (m + 1) * K = (m' + 1) * K := i1 (Units.ext (by simpa using hmm))
    have := Nat.eq_of_mul_eq_mul_right hK h2
    omega
  exact hq0 (Polynomial.eq_zero_of_infinite_isRoot q (Set.infinite_of_injective_forall_mem inj root))

variable {A : Type} [CommRing A] {f : Iwasawa (𝕆 R) 𝒯.G →+* A} {c : Half u × ν → Form u.K.fixingSubgroup ν A}

variable (t j) in
theorem step_core {x : MatRep F.G ν R}
    (hisRep : ∀ (r : Retr 𝒯 X T), Small T x → (r.rep x).IsRep (𝕀 R 𝒯.G) T.set)
    (hhere : ∀ (r : Retr 𝒯 X T), cpt (r.rep x) u = (locTw 𝒯.π (cpt x u)).map (Iwasawa.mapCoeff _ (PowerSeries.C (R := R))))
    (haway : ∀ (r : Retr 𝒯 X T) {v}, v ≠ u → cpt (r.rep x) v = (atInf x v).base _)
    (hpos : Small S x → ∀ v : B.PrimesAboveP F.K, AtEdge (𝕆.of R) (atInf x v) ∧
      IsPos t ((PowerSeries.C (R := R)).comp (j.comp (CharacterCase.CharacterBoundary.unr u.K))) (𝕆.of R) (atInf x v) (away t j x v))
    (h : Good X S x) (k : IsHalf x f c) (dp : S.DeepLE T) {P : Ideal A} [hP : P.IsPrime] (V : Finset F.Prime)
    (hV : ∀ v ∈ V, T.toCl (Gal.frob v) ∉ tameKer X.set S.set T)
    (hz : ∀ r : TameUnramifiedRetraction 𝒯 X S T, ∃ w : (𝕀 R 𝒯.G)ˣ,
      f (inc R _ (↑w * ∏ v ∈ V, (1 - r.1.rep x (Gal.frob v)).det)) * r.1.xi t j x f c ∈ P) :
    ∀ r : TameUnramifiedRetraction 𝒯 X S T, r.1.xi t j x f c ∈ P := by
  intro r₀
  by_contra h0
  obtain ⟨s, a, l, H⟩ := Univ.xi_expand t j hisRep hhere haway hpos h k dp r₀
  let Fh : 𝕀 R 𝒯.G →+* A := f.comp (inc R _)
  let Fb : 𝕀 R 𝒯.G →+* A ⧸ P := (Ideal.Quotient.mk P).comp Fh
  have hxi : ∀ r : TameUnramifiedRetraction 𝒯 X S T, r.1.xi t j x f c ∈ P ↔
      ∑ g ∈ s, Ideal.Quotient.mk P (a g) * Fb (Det.pu (PowerSeries R) r.1.φ (l g)) = 0 := by
    intro r
    obtain ⟨w, hw⟩ := H r
    have hwP : f (inc R _ w) ∉ P := fun m => hP.ne_top (Ideal.eq_top_of_isUnit_mem _ m (w.isUnit.map (f.comp (inc R _))))
    rw [hw]
    constructor
    · intro m
      have := (hP.mem_or_mem m).resolve_left hwP
      rw [← Ideal.Quotient.eq_zero_iff_mem] at this
      simpa [Fb, Fh, map_sum] using this
    · intro e0
      refine Ideal.mul_mem_left _ _ ?_
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      simpa [Fb, Fh, map_sum] using e0
  have hU : IsOpen {r : TameUnramifiedRetraction 𝒯 X S T | r.1.xi t j x f c ∉ P} := by
    have := (isClosed_zero (X := X) (S := S) Fb s (fun g => Ideal.Quotient.mk P (a g)) l).isOpen_compl
    convert this using 1
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, hxi r]
  have hrep : ∀ (r : TameUnramifiedRetraction 𝒯 X S T) (g : F.G), Fb (1 - r.1.rep x g).det =
      Fb (Det.pu (PowerSeries R) r.1.φ (1 - Univ.univ r₀.1 x g).det) := by
    intro r g
    rw [Univ.rep_eq x r₀.1 r.1 (fun g => (r.2.2 g).trans (r₀.2.2 g).symm), MatRep.map_apply,
      RingHom.map_det (Det.pu (PowerSeries R) r.1.φ), map_sub, map_one, RingHom.mapMatrix_apply]
  have hD : ∀ g : F.G, IsOpen {r : TameUnramifiedRetraction 𝒯 X S T | Fb (1 - r.1.rep x g).det ≠ 0} := by
    intro g
    have := (isClosed_zero (X := X) (S := S) Fb (Finset.univ : Finset Unit) (fun _ => 1)
      (fun _ => (1 - Univ.univ r₀.1 x g).det)).isOpen_compl
    convert this using 1
    ext r
    simp [hrep r g]
  obtain ⟨γ₀, hdγ, hγ⟩ := k.moves
  have hγF : ∀ n : ℕ, 0 < n → Fb (Iwasawa.of (PowerSeries R) γ₀) ^ n ≠ 1 := fun n hn e1 => by
    have hof : Fb (Iwasawa.of (PowerSeries R) γ₀) = Ideal.Quotient.mk P (f (Iwasawa.of (𝕆 R) γ₀)) := by
      simp [Fb, Fh, inc]
    have hmem : f (Iwasawa.of (𝕆 R) γ₀) ^ n - 1 ∈ P := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_one, ← hof, e1, sub_self]
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem (hγ n hn))
  have main : ∀ V' : Finset F.Prime, V' ⊆ V → ∀ W : Set (TameUnramifiedRetraction 𝒯 X S T), IsOpen W → W.Nonempty →
      ∃ r ∈ W, ∀ v ∈ V', Fb (1 - r.1.rep x (Gal.frob v)).det ≠ 0 := by
    intro V'
    refine Finset.induction_on V' ?_ ?_
    · intro _ W _ hne
      obtain ⟨r, hr⟩ := hne
      exact ⟨r, hr, by simp⟩
    · intro v V'' _ ih hsub W hW hne
      obtain ⟨r₁, hr₁W, hr₁⟩ := dense_eul Fb x h.le hdγ hγF (hV v (hsub (Finset.mem_insert_self _ _))) hW hne
      obtain ⟨r, ⟨hrW, hrv⟩, hr⟩ := ih ((Finset.subset_insert _ _).trans hsub)
        (W ∩ {r | Fb (1 - r.1.rep x (Gal.frob v)).det ≠ 0}) (hW.inter (hD _)) ⟨r₁, hr₁W, hr₁⟩
      refine ⟨r, hrW, fun v' hv' => ?_⟩
      rcases Finset.mem_insert.1 hv' with rfl | hv'
      · exact hrv
      · exact hr v' hv'
  obtain ⟨r, hrU, hr⟩ := main V subset_rfl _ hU ⟨r₀, h0⟩
  obtain ⟨w, hw⟩ := hz r
  rcases hP.mem_or_mem hw with m | m
  · rw [← Ideal.Quotient.eq_zero_iff_mem] at m
    have e2 : Ideal.Quotient.mk P (f (inc R _ (↑w * ∏ v ∈ V, (1 - r.1.rep x (Gal.frob v)).det))) =
        Fb ↑w * ∏ v ∈ V, Fb (1 - r.1.rep x (Gal.frob v)).det := by
      simp [Fb, Fh, map_prod]
    rw [e2] at m
    rcases mul_eq_zero.1 m with m1 | m1
    · exact (w.isUnit.map Fb).ne_zero m1
    · obtain ⟨v, hv, hv0⟩ := Finset.prod_eq_zero_iff.1 m1
      exact hr v hv hv0
  · exact hrU m

end ArtinAllFieldsProofs.RetractionZeroLocus.MonoC
