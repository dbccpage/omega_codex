import Gln.ArtinConjecture.AllFields.EveryField.Companions.HyperplaneJets
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Exponentials.SingleTwist
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Exponentials.DualNumbers
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Exponentials.AffinoidBanachRing
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Pole.RankLemmas
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {𝒯 : Torus K} {t : Bool} {C : CompleteFieldOverPadicComplex p}
  {Λ : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ] {m : Emb p K → ℤ}
variable {ν : Type} [Fintype ν] [DecidableEq ν] {Fr : Blk.Frame K}

open scoped ArtinSoluble.L.Blk.Sen ArtinSoluble.L.Blk.GalAux
open ArtinSoluble.L.Blk (Spec ofChar)
open ArtinSoluble.L.Blk.Sen (xz wt_xz)
open LocalAtP.CriticalPoints₂ (ch diag_galK_eq_ch)
open LocalAtP.Kinds (MaxNormDualNumber MaxNormDualNumber.q MaxNormDualNumber.q_apply MaxNormDualNumber.ε MaxNormDualNumber.im)

namespace RigidExponentials
theorem odd : p ≠ 2 := by have : 7 ≤ p := Fact.out; omega

variable (K t) in
theorem rigid : Nonempty (cmType K t) := (Finset.card_pos.1 (by have := CohomologyPosition.BoundarySplittingRank.two_card K t ▸ Module.finrank_pos (R := ℚ_[p]) (M := K); omega)).to_subtype

theorem weight_ordinary_character {V : MatRep K.fixingSubgroup ν C} {w} (o : IsOrd V w) (i) (σ : Emb p K) : L.wt (ch o i) σ = w i := LocalAtP.CriticalPoints₂.wt_of_type (LocalAtP.CriticalPoints₂.ofType_ch o i) σ

theorem wt_hyp {β : Kˣ →ₜ* Cˣ} {σ : cmType K t} {k : ℤ} (e : L.wt β σ.1 = k) (le : 2 ≤ m σ + k) {χ} (h : χ ∈ 𝒯.hyp t C m) :
    0 < (m σ + k).toNat ∧ L.wt ⇑(β * χ.comp 𝒯.S.π) σ.1 = (m σ + k).toNat :=
  ⟨by omega, by rw [wt_mul, e, h σ σ.2, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_add, add_comm]⟩

theorem cont {R : Type} [NormedCommRing R] (χ : 𝒯.G →ₜ* Rˣ) : Continuous fun g => (χ (𝒯.π g) : R) := Units.continuous_val.comp (χ.comp 𝒯.π).continuous

namespace AffinoidBanachRing
variable {U : Set (Chars 𝒯.G C)} (B : AffinoidBanachRing p U) (β : Kˣ →ₜ* Cˣ)
abbrev char : Kˣ →ₜ* B.Rˣ := Blk.push B.up B.cont β * B.ψ.comp 𝒯.S.π

theorem spec {χ} (h : χ ∈ U) : Spec (B.ev χ) (B.char β) (β * χ.comp 𝒯.S.π) :=
  ⟨B.hom_ev χ, fun _ => ((B.ev χ).map_mul ..).trans (congrArg₂ _ (B.ev_up ..) (B.ev_ψ χ h _))⟩

theorem wt_char (ne : U.Nonempty) {σ : Emb p K} {k : ℕ} (h : ∀ χ ∈ U, 0 < k ∧ L.wt ⇑(β * χ.comp 𝒯.S.π) σ = k) : 0 < k ∧ L.wt (B.char β) σ = k :=
  ⟨(h _ ne.some_mem).1, B.ext _ _ fun χ m => by rw [← (B.spec β m).wt_eq (B.lin_ev χ), (h χ m).2, map_natCast]⟩
end AffinoidBanachRing

theorem tangent (γ : Path 𝒯 t C m) : ∃ U ⊆ 𝒯.hyp t C m, γ.χ ∈ U ∧ ∃ (B : AffinoidBanachRing p U) (φ : B.R →+* MaxNormDualNumber C), Blk.IsLin p φ ∧ Continuous φ ∧
    ∀ a f, (∀ χ ∈ U, B.ev χ a = f χ) → φ a = MaxNormDualNumber.q (γ.jet f) ∧ B.ev γ.χ a = (γ.jet f).constantCoeff := by
  obtain ⟨U₀, sub, aff, r, le⟩ := γ.jet_le (A := C)
  have hc : Continuous fun g => algebraMap ℂ_[p] C (ArtinSoluble.P.padicLogarithm (γ.κ g).1) := (continuous_algebraMap ℂ_[p] C).comp (Chars.continuous_padicLog_char p γ.κ)
  have hd (a b) := (congrArg (algebraMap ℂ_[p] C) (Chars.padicLog_char_apply_mul p γ.κ a b)).trans (RingHom.map_add ..)
  obtain ⟨U, s, aff, big, ev⟩ : ∃ U ⊆ 𝒯.hyp t C m, Chars.Affinoid U ∧ U₀ ⊆ U ∧ ∀ᶠ x in 𝓝 0, γ.pt x ∈ U :=
    ⟨_, Set.inter_subset_right, (aff.union ((Chars.affinoid_ball (p := p) one_half_lt_one).affine γ.χ (.id _))).mono Set.inter_subset_left,
      fun _ h => ⟨.inl h, sub h⟩, ((An.Runge.ev_exp (p := p) hc hd one_half_pos).and γ.pt_mem).mono fun _ h => ⟨.inr ⟨_, h.1.1, rfl⟩, h.2⟩⟩
  have mem : γ.χ ∈ U := γ.pt_zero ▸ ev.self_of_nhds
  obtain ⟨B⟩ := nonempty_banach_ring_of_affinoid p aff ⟨_, mem⟩
  choose c sum using fun a => An.HolOn.series p (χ₁ := γ.χ) (fun _ h _ => (B.approx a).mono h) hc hd ev
  have jet (a f) (e : ∀ χ ∈ U, B.ev χ a = (f : Chars 𝒯.G C → C) χ) : γ.jet f = .mk (c a) :=
    γ.jet_eq ((ev.and (sum a)).mono fun x h => by simp only [PowerSeries.coeff_mk, ← e _ h.1]; exact h.2)
  let _ : NontriviallyNormedField C := ⟨let ⟨a, h⟩ := NormedField.exists_one_lt_norm ℚ_[p]; ⟨algebraMap _ C a, by rwa [norm_algebraMap']⟩⟩
  have D (a) : HasDerivAt (fun x => B.ev (γ.pt x) a) (c a 1) 0 := by
    have : HasFPowerSeriesAt (𝕜 := C) (fun x => B.ev (γ.pt x) a) (.ofScalars C (c a)) 0 :=
      hasFPowerSeriesAt_iff.2 (by simp only [FormalMultilinearSeries.coeff_ofScalars, zero_add]; exact sum a)
    simpa using this.hasDerivAt
  have zero (a) : B.ev γ.χ a = c a 0 := by
    rw [← γ.pt_zero]; exact ((sum a).self_of_nhds.unique (hasSum_single 0 (by simp +contextual))).trans (by simp)
  have add (a b) : c (a + b) 1 = c a 1 + c b 1 := (D _).unique (by simpa only [map_add] using (D a).fun_add (D b))
  have mul (a b) : c (a * b) 1 = c a 1 * B.ev γ.χ b + B.ev γ.χ a * c b 1 := (D _).unique (by simpa only [map_mul, γ.pt_zero] using (D a).fun_mul (D b))
  have up (a) : c (B.up a) 1 = 0 := (D _).unique (by simpa only [B.ev_up] using hasDerivAt_const (0 : C) a)
  obtain ⟨φ, hφ⟩ : ∃ φ : B.R →+* MaxNormDualNumber C, ⇑φ = fun a => algebraMap C _ (B.ev γ.χ a) + algebraMap C _ (c a 1) * MaxNormDualNumber.ε C := by
    refine ⟨.mk' ⟨⟨fun a => algebraMap C (MaxNormDualNumber C) (B.ev γ.χ a) + algebraMap C (MaxNormDualNumber C) (c a 1) * MaxNormDualNumber.ε C, ?_⟩, fun a b => ?_⟩ fun a b => ?_, rfl⟩
    · rw [← B.up.map_one]; simp only [up]; simp
    · simp only [mul, map_add, map_mul]
      linear_combination -(algebraMap C (MaxNormDualNumber C) (c a 1) * algebraMap C (MaxNormDualNumber C) (c b 1)) * LocalAtP.Kinds.MaxNormDualNumber.ε_sq (C := C)
    · simp only [MonoidHom.coe_mk, OneHom.coe_mk, add, map_add]; ring
  refine ⟨U, s, mem, B, φ, fun a => ?_, ?_, fun a f e => by simp [jet a f e, MaxNormDualNumber.q_apply, hφ, zero]⟩
  · rw [← B.lin]; simp only [hφ, up, B.ev_up, LocalAtP.Kinds.MaxNormDualNumber.tower, map_zero, zero_mul, add_zero]
  have : Continuous (c · 1) := AddMonoidHomClass.continuous_of_bound (AddMonoidHom.mk' (c · 1) add) r fun a => by
    simpa [jet a (B.ev · a) fun _ _ => rfl, mul_comm] using le _ _ ((B.approx a).mono big) (fun χ _ => B.le χ a) 1
  rw [hφ]; exact ((continuous_algebraMap C _).comp (B.hom_ev _).cont).add (((continuous_algebraMap C _).comp this).mul continuous_const)
end RigidExponentials

set_option maxHeartbeats 800000
variable (𝒯 Fr) in
theorem exists_exps {V : MatRep K.fixingSubgroup ν C} {w} (o : IsOrd V w) (hi : High t m w) : ∃ e : Chars 𝒯.G C → _, IsExps t m V Fr w e ∧
    ∀ i l 𝔰 (γ : Path 𝒯 t C m), (∀ k, w l ≤ w k ∧ w k ≤ w i) → V2 V l (w i - w l) → IsComp t m 𝔰 (w i) →
      (∀ s, γ.χ (𝒯.π (weilToGalois s)) * V (weilToGalois s) l l = algebraMap _ C (Blk.mono (m · + w l) (recip s))) →
      ∀ (a : cmType K t × ν → C) v, (∀ g, ∑ k, a k • e γ.χ k g = (γ.χ (𝒯.π g) : C) • V g *ᵥ v - v) → a = 0 := by
  have hp : p ≠ 2 := RigidExponentials.odd
  have := Blk.Sen.char0 p C
  choose κ X col using RigidExponentials.exists_col Fr hp o
  have lk (χ : Chars 𝒯.G C) := RigidExponentials.link o (η := χ.comp 𝒯.S.π) (RigidExponentials.cont χ) fun s => by rw [← 𝒯.π_recip]; rfl
  have wts (b : cmType K t × ν) {χ} (h : χ ∈ 𝒯.hyp t C m) := RigidExponentials.wt_hyp (β := ch o b.2 * xz C fun _ : Emb p K => (κ : ℤ)) (σ := b.1) (k := w b.2 + κ)
    (by rw [wt_mul, RigidExponentials.weight_ordinary_character, wt_xz, Int.cast_add]) (by have := hi _ b.1.2 b.2; omega) h
  choose c hc using fun σ => (RigidExponentials.unit_val (R := C) Fr hp σ fun _ => κ).exists_left_inv
  choose z hz cl using fun (b : cmType K t × ν) χ => (lk χ).surj (c b.1 • (RigidExponentials.per_tw (col b.2).per _).mul (Fr.exp _ b.1))
  obtain ⟨σ⟩ := RigidExponentials.rigid K t
  obtain ⟨s, q, hq, one⟩ := RigidExponentials.unity C σ.1
  choose g hg using Blk.recip_surjective (K := K)
  have key (b : cmType K t × ν) := RigidExponentials.glue (X := 𝒯.hyp t C m) (d := fun χ g => (χ (𝒯.π g) : C) • V g - 1)
    (fun g i k => by
      simp only [Matrix.sub_apply, Matrix.smul_apply]; exact ((Chars.Hol.apply (𝒯.π g)).smul (.const (V g i k))).sub (.const _)) (LocalAtP.CriticalPoints₂.ord_inj o)
    (fun χ g i k h => by simp [o.tri g i k h, ne_of_apply_ne w h.ne])
    (L := fun i u χ => ((m σ + w i).toNat : C)⁻¹ * q u (ch o i * χ.comp 𝒯.S.π))
    (fun i u => (Chars.Hol.const ((m σ + w i).toNat : C)⁻¹).smul ((hq u).affine (ch o i) 𝒯.S.π)) (fun u => weilToGalois (g u.1))
    (fun χ h i => by
      obtain ⟨pos, e⟩ := RigidExponentials.wt_hyp (RigidExponentials.weight_ordinary_character o i σ.1) (hi σ σ.2 i) h
      simp only [mul_assoc]
      rw [← Finset.mul_sum, inv_mul_eq_one₀ (Nat.cast_ne_zero.2 pos.ne'), ← e, ← one]
      exact Finset.sum_congr rfl fun u _ => congrArg _ (by simp [diag_galK_eq_ch o, ← 𝒯.π_recip, hg, mul_comm])) (z b) fun U sub aff ne => by
      obtain ⟨B⟩ := RigidExponentials.nonempty_banach_ring_of_affinoid p aff ne
      have P := RigidExponentials.per_tw (β := Blk.push B.up B.cont (ch o b.2 * xz C fun _ : Emb p K => (κ : ℤ)))
        (LocalAtP.Kinds.period_map (col b.2).per (B.lin.isHom B.cont)) (B.ψ.comp 𝒯.S.π)
      generalize hρ : LocalAtP.twist (LocalAtP.mapRep B.up B.cont (RigidExponentials.twistRepresentation o)) (B.ψ.comp 𝒯.S.π) = ρ at P
      have l : RigidExponentials.Link (fun g => (B.ψ (𝒯.π g) : B.R) • (V g).map B.up) ρ := ⟨(RigidExponentials.cont B.ψ).smul (o.cont.matrix_map B.cont), by simp [← hρ, 𝒯.π_recip]⟩
      obtain ⟨y, hy, e⟩ := l.surj (B.up (c b.1) • P.mul (Fr.exp _ b.1))
      refine ⟨fun χ g i => B.ev χ (y g i), fun _ _ => B.approx _, fun χ h => ?_⟩
      have ov : Blk.Over (B.ev χ) ρ (LocalAtP.twist (RigidExponentials.twistRepresentation o) (χ.comp 𝒯.S.π)) := ⟨B.hom_ev χ, by simp [← hρ, B.ev_up, B.ev_ψ χ h]⟩
      obtain ⟨mem, k⟩ := l.map (lk χ) ov hy
      refine ((lk χ).eq_iff mem).1 ⟨hz b χ, ?_⟩
      rw [k, e, cl, map_smulₛₗ, B.ev_up, (B.spec _ h).over.map_mul ov P (RigidExponentials.per_tw (col b.2).per _),
        ← Fr.map_exp hp (B.spec _ h) (B.lin_ev χ) ⟨_, B.wt_char _ ne fun _ h => wts b (sub h)⟩]
      · rfl
      have (f : C →+* C) (h : Blk.IsHom p f) (e : f = .id _) (x) : Blk.Per.map h x = x := by subst e; exact Blk.Per.map_id ..
      exact Matrix.ext fun _ _ => (Blk.Per.map_map ..).trans (this _ _ (RingHom.ext (B.ev_up χ)) _)
  choose e hol off he using key
  have rep (b χ h) := (((lk χ).eq_iff (z := e b χ) (hz b χ)).2 (he b χ h).1).imp_right (·.trans (cl b χ))
  have lead (b : cmType K t × ν) (χ : Chars 𝒯.G C) (h) := (col b.2).lead (η := χ.comp 𝒯.S.π) (RigidExponentials.cont χ) (fun s => by rw [← 𝒯.π_recip]; rfl) (rep b χ h).1
    ((rep b χ h).2.trans (LinearMap.map_smul ..).symm) (fun i v k => (he b χ h).2 i v (by simpa using k)) (Blk.Sen.shift_iff.2 (mul_right_comm ..))
  refine ⟨fun χ b => e b χ, ⟨hol, fun χ h b => ⟨(rep b χ h).1, fun ρ k => ?_⟩, fun χ b g i lt => ?_, fun χ h b δ k => ?_⟩, fun i l 𝔰 γ ex v2 cp k a v rel => ?_⟩
  · obtain rfl := DFunLike.ext _ ρ fun s => ((lk χ).2 s).symm.trans (k s)
    have pos := Fr.exp_mem_pos hp ⟨_, wts b h⟩
    rw [show side b.1.1 = t from (Finset.mem_filter.1 b.1.2).2] at pos
    rw [(rep b χ h).2]; exact Submodule.smul_mem _ _ (Blk.IsPeriod.mul_pos _ pos)
  · by_cases h : χ ∈ 𝒯.hyp t C m
    exacts [(lead b χ h).1 g i lt, congrFun₂ (off b χ h) g i]
  · obtain rfl : δ = ch o b.2 * χ.comp 𝒯.S.π := DFunLike.ext _ _ fun u => Units.ext (by rw [← hg u, k, diag_galK_eq_ch o, ← 𝒯.π_recip, mul_comm]; rfl)
    refine (lead b χ h).2.trans ?_
    rw [LinearMap.map_smul, Fr.shift_exp hp _ ⟨_, RigidExponentials.wt_hyp (RigidExponentials.weight_ordinary_character o b.2 b.1.1) (hi _ b.1.2 _) h⟩, ← Blk.Sen.val_prod Fr hp, smul_smul, hc, one_smul]
  replace rel := (lk γ.χ).rel (fun b => (rep b _ γ.mem_hyp).1) (a := a) (v := v) fun g => by rw [Matrix.smul_mulVec]; exact rel g
  simp only [(rep _ _ γ.mem_hyp).2, smul_smul] at rel
  refine funext fun b => eq_zero_of_ne_zero_of_mul_right_eq_zero (left_ne_zero_of_mul_eq_one (hc b.1)) <|
    RigidExponentials.independent Fr hp (fun k => (ex k).1) col hi (fun k => (ex k).2) v2 cp.moves cp.one cp.le (eq_inv_mul_of_mul_eq ?_) rel b.2 b.1
  exact DFunLike.ext _ _ fun u => Units.ext (by rw [← hg u, Blk.Sen.xz_apply, ← k, diag_galK_eq_ch o, ← 𝒯.π_recip, mul_comm]; rfl)

theorem IsExps.order {V : MatRep K.fixingSubgroup Unit C} {w e} (h : IsExps (𝒯 := 𝒯) t m V Fr w e) (o : IsOrd V w) (hi : High t m w) (γ : Path 𝒯 t C m) :
    ∃ g : Option (cmType K t) → K.fixingSubgroup, ¬ PowerSeries.X ^ (collisionCount t m w + 1) ∣ γ.jet fun χ => (Matrix.of fun a (b : Option (cmType K t)) =>
      b.elim ((χ (𝒯.π (g a)) : C) * V (g a) () () - 1) fun σ => e χ (σ, ()) (g a) ()).det := by
  by_contra! dvd
  have hp : p ≠ 2 := RigidExponentials.odd
  have := Blk.Sen.char0 p C
  obtain ⟨U, sub, mem, B, φ, lin, cont, jet⟩ := RigidExponentials.tangent γ
  obtain ⟨k, hk⟩ : ∃ k : Emb p K → ℕ, ∀ σ, k σ = if σ ∈ cmType K t then (m σ + w ()).toNat else 0 := ⟨_, fun _ => rfl⟩
  let f (g) : B.R := B.ψ (𝒯.π g) * B.up (V g () ())
  have l : RigidExponentials.Link (RigidExponentials.one f) (ofChar (B.char (ch o ()))) :=
    .char ((RigidExponentials.cont B.ψ).mul (B.cont.comp (o.cont.matrix_elem _ _))) fun s => by simp only [f, diag_galK_eq_ch o, ← 𝒯.π_recip]; exact mul_comm ..
  choose z hz using fun σ : cmType K t => l.surj (Fr.exp _ σ)
  have fam : RigidExponentials.Fam Fr f _ k z := ⟨l, fun σ => by
    rw [hk, if_pos σ.2]; exact B.wt_char _ ⟨_, mem⟩ fun _ h => RigidExponentials.wt_hyp (RigidExponentials.weight_ordinary_character o () σ.1) (hi σ σ.2 ()) (sub h), hz⟩
  have det (g : Option (cmType K t) → K.fixingSubgroup) : ∃ s : C⟦X⟧, PowerSeries.X ^ (collisionCount t m w + 1) ∣ s ∧
      φ ((RigidExponentials.mat f z).submatrix g id).det = MaxNormDualNumber.q s ∧ B.ev γ.χ ((RigidExponentials.mat f z).submatrix g id).det = s.constantCoeff := by
    refine ⟨_, dvd g, jet _ _ fun χ mem => ?_⟩
    have a := fam.map hp (B.spec _ mem) (B.lin_ev χ)
    have ef (g) : B.ev χ (f g) = χ (𝒯.π g) * V g () () := by simp [f, B.ev_up, B.ev_ψ χ mem]
    simp only [Function.comp_def, ef] at a
    choose v hv using fun σ => (a.link.eq_iff (z := e χ (σ, ())) (a.cl σ).1).1 ⟨(h.pos χ (sub mem) _).1,
      (h.diag χ (sub mem) (σ, ()) _ fun s => (congrFun₂ (a.link.2 s) () ()).symm).trans (a.cl σ).2.symm⟩
    rw [RingHom.map_det, ← Matrix.det_transpose, eq_comm, ← Matrix.det_transpose]
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const (fun b => b.elim 0 (v · ())) none rfl ?_
    rintro (_ | σ) j <;> simp [RigidExponentials.mat, ef, hv, Matrix.sub_mulVec]
    ring
  obtain ⟨σ⟩ := RigidExponentials.rigid K t
  have coll : Coll t (m · + w ()) := by
    obtain ⟨b, ne, hb⟩ := LocalAtP.Kinds.exists_rel_field ((RigidExponentials.mat f z).map (B.ev γ.χ)) fun g => by
      obtain ⟨_, ⟨s, rfl⟩, -, e⟩ := det g
      rw [RingHom.map_det] at e; exact e.trans (by simp)
    rw [RigidExponentials.mat_map] at hb
    obtain ⟨-, j, e⟩ := (fam.map hp (B.spec _ mem) (B.lin_ev _)).centre hp hb ne σ
    have eq (σ) : k σ + -j σ = m σ + w () := Int.cast_injective (α := C) <| (wt_xz (R := C) (σ := σ) fun σ => k σ + -j σ).symm.trans <| by
      rw [← e, wt_mul, RigidExponentials.weight_ordinary_character, LocalAtP.CriticalPoints₂.wt_of_type γ.centre, Int.cast_add, add_comm]
    refine ⟨?_, fun σ n => by simp [← eq, hk, n]⟩
    have one : ‖((ch o () * γ.χ.comp 𝒯.S.π) (Blk.BlockBundleRank.P K) : C)‖ = 1 := by rw [𝒯.π_eq]; exact LocalAtP.CriticalPoints₂.norm_eq_one (LocalAtP.CriticalPoints₂.chG o () * γ.χ.comp 𝒯.π) _
    have x (n : Emb p K → ℤ) : xz C n = Blk.BlockBundleRank.X C n := by_contra fun h => Blk.Sen.avoids_mono.1 (Blk.BlockBundleRank.avoids0.2 h) rfl
    simp only [eq] at e
    rwa [e, x, Blk.BlockBundleRank.X_P, norm_zpow, zpow_eq_one_iff_right₀ (norm_nonneg _) (inferInstance : Blk.Coef p C).norm_p.ne] at one
  have n : collisionCount t m w = 1 := by rw [collisionCount, Fintype.sum_unique, if_pos coll]
  have zero := (fam.map hp ((lin.isHom cont).spec _) lin).dual hp σ fun g => by
    obtain ⟨_, ⟨s, rfl⟩, e, -⟩ := det g
    rw [RingHom.map_det, map_mul, map_pow] at e
    rw [← RigidExponentials.mat_map]; exact e.trans (by simp [n, MaxNormDualNumber.q_apply, sq])
  refine γ.inf (Chars.isOfFinOrder_of_padicLog_eq_zero p (𝒯.onto.forall.2 <| congrFun <|
    Blk.denseRange_weilToGalois.equalizer ((Chars.continuous_padicLog_char p γ.κ).comp (map_continuous 𝒯.π)) (continuous_const (y := 0)) <| funext fun s => ?_))
  have e : MaxNormDualNumber.im (φ (B.up (ch o () (recip s)) * B.ψ (𝒯.S.π (recip s)))) = 0 := zero (recip s)
  have im (a : C⟦X⟧) : MaxNormDualNumber.im (MaxNormDualNumber.q a) = a.coeff 1 := by simp [MaxNormDualNumber.q_apply, Algebra.algebraMap_eq_smul_one]
  rw [map_mul, (jet _ _ fun χ _ => B.ev_up χ (ch o () (recip s))).1, (jet _ _ fun χ h => B.ev_ψ χ h (𝒯.S.π (recip s))).1, ← map_mul, im, γ.jet_const,
    PowerSeries.coeff_C_mul, γ.jet_char, 𝒯.π_recip] at e
  simpa using e

end ArtinAllFields.EF.Companions₂
