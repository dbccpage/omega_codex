import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.GodementJacquet (Mx TsF muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} {a : Weil t →ₜ* (kv v)ˣ} {ε : Constants} {par : Map v t}

namespace LevelsLc
variable {n m m' : ℕ}
section
omit [AdeleTopologyProperties K]
def IsoOnMaximalCompact (π π' : Irr v n) : Prop := ∃ e : π.V ≃ₗ[ℂ] π'.V, ∀ κ ∈ KO v n, ∀ x, π'.ρ κ (e x) = e (π.ρ κ x)
theorem symm_comm {π π' : Irr v n} {e : π.V ≃ₗ[ℂ] π'.V} (h : ∀ κ ∈ KO v n, ∀ x, π'.ρ κ (e x) = e (π.ρ κ x)) : ∀ κ ∈ KO v n, ∀ x, π.ρ κ (e.symm x) = e.symm (π'.ρ κ x) := fun κ c x => by
  obtain ⟨x, rfl⟩ := e.surjective x
  simp [h κ c]
theorem IsoOnMaximalCompact.trans {π π' π'' : Irr v n} (h : IsoOnMaximalCompact π π') (h' : IsoOnMaximalCompact π' π'') : IsoOnMaximalCompact π π'' := have ⟨e, a⟩ := h; have ⟨f, b⟩ := h'
  ⟨e.trans f, fun κ c x => by simp [a κ c, b κ c]⟩
theorem of_twist {π π' : Irr v n} {s} (h : π.Twist π' (absPow s)) : IsoOnMaximalCompact π π' := h.imp fun e h κ c x => by
  rw [h, absPow, show ‖(GeneralLinearGroup.det κ).val‖ = 1 from (Pairs.mem_integralGL_iff_norm_det_eq_one.1 c).2]; simp
theorem finrank_image {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {f : V →ₗ[ℂ] W} (h : Function.Injective f) (S : Set V) :
    Set.finrank ℂ (f '' S) = Set.finrank ℂ S := by
  rw [Set.finrank, Submodule.span_image]
  exact (Submodule.equivMapOfInjective f h _).finrank_eq.symm
theorem IsoOnMaximalCompact.level {π π' : Irr v (m + 1)} {c} (h : IsoOnMaximalCompact π π') (k : π.HasLevel c) : π'.HasLevel c := fun l => by
  obtain ⟨e, h⟩ := h
  rw [← k l, ← finrank_image (f := e.toLinearMap) e.injective]
  congr 1
  ext x
  obtain ⟨x, rfl⟩ := e.surjective x
  rw [LinearEquiv.coe_coe, e.injective.mem_set_image]
  exact forall₂_congr fun κ c => by rw [h κ c.1, e.injective.eq_iff]

variable {h : m + m' = n} {π π' : Irr v n} {τ σ : Irr v m} {τ' σ' : Irr v m'} {ℓ : π.V →ₗ[ℂ] τ.V ⊗[ℂ] τ'.V} {ℓ' : π'.V →ₗ[ℂ] σ.V ⊗[ℂ] σ'.V}
theorem isInduced_ext_maximalCompact (A : π.IsInduced h τ τ' ℓ) {x x'} (c : ∀ κ ∈ KO v n, ℓ (π.ρ κ x) = ℓ (π.ρ κ x')) : x = x' := A.injOn trivial trivial <| funext fun g => by
  obtain ⟨y, a, b, B, κ, k, rfl⟩ := iwasawa_blocks h g
  exact ((A.mapsTo (Set.mem_univ x)).1 y a b κ B).trans ((congrArg _ (c κ k)).trans ((A.mapsTo (Set.mem_univ x')).1 y a b κ B).symm)
theorem exists_vector (A : π.IsInduced h τ τ' ℓ) (A' : π'.IsInduced h σ σ' ℓ') {e : τ.V ≃ₗ[ℂ] σ.V} {e' : τ'.V ≃ₗ[ℂ] σ'.V} (he : ∀ κ ∈ KO v m, ∀ x, σ.ρ κ (e x) = e (τ.ρ κ x))
    (he' : ∀ κ ∈ KO v m', ∀ x, σ'.ρ κ (e' x) = e' (τ'.ρ κ x)) (x) : ∃ x', ∀ κ ∈ KO v n, ℓ' (π'.ρ κ x') = TensorProduct.congr e e' (ℓ (π.ρ κ x)) := by
  obtain ⟨c, d, f⟩ := A.mapsTo (Set.mem_univ x)
  have i a (ha : a ∈ KO v m) b (hb : b ∈ KO v m') z : levi σ σ' a b (TensorProduct.congr e e' z) = TensorProduct.congr e e' (levi τ τ' a b z) := by
    induction z with
    | tmul x y => simp [levi_tmul, he a ha, he' b hb]
    | add x y hx hy => simp [hx, hy]
  choose y a b B κ k E using iwasawa_blocks (v := v) h
  let F (g : GLv v n) := levi σ σ' (a g) (b g) (TensorProduct.congr e e' (ℓ (π.ρ (κ g) x)))
  have u {y' a' b' κ'} (B' : Blocks h y' a' b') (k' : κ' ∈ KO v n) : F (y' * κ') = levi σ σ' a' b' (TensorProduct.congr e e' (ℓ (π.ρ κ' x))) := by
    have z := B'.inv.mul (B (y' * κ'))
    have w : κ' = y'⁻¹ * y (y' * κ') * κ (y' * κ') := by rw [mul_assoc, ← E, inv_mul_cancel_left]
    have o := z.blocks_mem_maximalCompact (by rw [eq_mul_inv_of_mul_eq w.symm]; exact mul_mem k' (inv_mem (k _)))
    have := c _ _ _ (κ (y' * κ')) z
    beta_reduce at this
    rw [← w] at this
    rw [this, ← i _ o.1 _ o.2, ← Module.End.mul_apply, ← levi_mul, mul_inv_cancel_left, mul_inv_cancel_left]
  obtain ⟨x', -, r⟩ := A'.surjOn (a := F) ⟨fun y' a' b' g B' => by
    rw [show y' * g = y' * y g * κ g by rw [mul_assoc, ← E], u (B'.mul (B g)) (k g), levi_mul]; rfl,
    d, fun o ho g => by
    rw [show g * o = y g * (κ g * o) by rw [← mul_assoc, ← E], u (B g) (mul_mem (k g) ho.1), show ℓ _ = _ from f o ho (κ g)]⟩
  refine ⟨x', fun o ho => (congrFun r o).trans ?_⟩
  simpa [levi_one] using u (blocks_one h) ho
theorem induced (A : π.IsInduced h τ τ' ℓ) (A' : π'.IsInduced h σ σ' ℓ') (i : IsoOnMaximalCompact τ σ) (i' : IsoOnMaximalCompact τ' σ') : IsoOnMaximalCompact π π' := by
  obtain ⟨e, he⟩ := i
  obtain ⟨e', he'⟩ := i'
  choose D hD using exists_vector A A' he he'
  refine ⟨.ofBijective ⟨⟨D, fun x y => isInduced_ext_maximalCompact A' fun g c => by simp [hD _ g c]⟩, fun z x => isInduced_ext_maximalCompact A' fun g c => by simp [hD _ g c]⟩ ⟨fun x y c => isInduced_ext_maximalCompact A fun g k => ?_, fun x' => ?_⟩,
    fun o ho x => isInduced_ext_maximalCompact A' fun g k => ?_⟩
  · exact (TensorProduct.congr e e').injective (by rw [← hD _ g k, ← hD _ g k, show D x = D y from c])
  · obtain ⟨x, c⟩ := exists_vector A' A (symm_comm he) (symm_comm he') x'
    exact ⟨x, isInduced_ext_maximalCompact A' fun g k => (hD x g k).trans (by rw [c g k, ← TensorProduct.congr_symm, LinearEquiv.apply_symm_apply])⟩
  · exact (congrArg ℓ' (rep_mul ..).symm).trans ((hD x _ (mul_mem k ho)).trans ((congrArg _ (congrArg ℓ (rep_mul ..))).trans (hD _ g k).symm))
end

open GeneralLinearForms.Newforms in
theorem level_of_place {π : Irr v (m + 1)} {F : CuspEigenformOfRank K m} {i} (c : IsComponent F.f π.ρ i) {a β w} (h : AtPlace F v a β w) : π.HasLevel a := fun l => by
  have inj : Function.Injective i := (injective_iff_map_eq_zero _).2 fun x e => by_contra fun z => (c.cl x z).1.ne e
  have fx l x : Fix v l (i x) ↔ Fixed π.ρ (MirahoricSubgroup v m l) x := by
    obtain ⟨ϖ, u⟩ : ∃ ϖ, Unif v ϖ := (Pairs.exists_standard' K).elim fun L _ => ⟨_, (L v).unif⟩
    have r {ϖ} (u : Unif v ϖ) κ : κ ∈ MirahoricSubgroup v m l ↔ κ ∈ KO v (m + 1) ∧ LocalLevelBound.Row v (ϖ.val ^ l) κ.val := by
      simp only [MirahoricSubgroup, LocalLevelBound.Row, Set.mem_ofPred_eq, norm_pow, Pairs.norm_unif u, inv_pow]
    refine ⟨fun k κ a => inj (funext fun g => (c.comm ..).trans (k ϖ u κ a.1 ((r u κ).1 a).2 g)), fun k ϖ u κ a b g => ?_⟩
    rw [← c.comm, k κ ((r u κ).2 ⟨a, b⟩)]
  have st : F.Stable v (LinearMap.range i) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨(em (x = 0)).imp (fun e => by simp [e]) (c.cl x), fun y => ⟨π.ρ y x, funext (c.comm y x)⟩⟩
  obtain ⟨x₀, h₀⟩ := exists_ne (0 : π.V)
  have le := h.least _ st fun e => h₀ (inj (by simp [LinearMap.range_eq_bot.1 e]))
  split_ifs with k
  · obtain ⟨_, ⟨x, rfl⟩, z, f⟩ := (le a).2 le_rfl
    have x0 : x ≠ 0 := fun e => z (by simp [e])
    rw [← (h.dimension _ (c.cl x x0) f).2, ← finrank_image inj, Nat.add_sub_cancel' k, ← GodementJacquetLocalFactors.Model.range c x0]
    congr 1
    exact Set.ext fun ψ => ⟨fun ⟨y, a, b⟩ => ⟨⟨y, b⟩, b ▸ (fx l y).2 a⟩, fun ⟨⟨y, b⟩, a⟩ => ⟨y, (fx l y).1 (b ▸ a), b⟩⟩
  · rw [Set.finrank, (Submodule.span_eq_bot (s := {x | Fixed π.ρ (MirahoricSubgroup v m l) x})).2 fun x a => by_contra fun z => k ((le l).1 ⟨_, ⟨x, rfl⟩, (c.cl x z).1.ne, (fx l x).2 a⟩), finrank_bot]

theorem global [Footing] (H : Ctx L R a ε par) {π : Irr v (m + 1)} {γ β} {c : ℕ} (h : π.Global γ) (r : Roots v (par π) β) (e : conductor (par π) β = c) : π.HasLevel c := by
  have P := H.built.global.compatible π γ h
  obtain ⟨φ, hφ, i, k, rfl⟩ := h
  let F : Newforms.CuspEigenformOfRank K m := ⟨φ, hφ, CuspWhittakerModels.eigen k⟩
  obtain ⟨𝔠, b, w, h⟩ := Newforms.noPremise K m F
  obtain ⟨A, hA⟩ := H.laws.2
  obtain ⟨l, -, -, q⟩ := ((hA K).1 H.set.good).1.constants
  have j := (l F.f v F.eigen _ _ _).2 ⟨rfl, rfl⟩
  have d := (((h.place v).equation _ _ _).1 ⟨fun z hz => ⟨(j.1 z hz).1, (pow_le_one₀ (norm_nonneg _) (j.1 z hz).2).trans_lt Pairs.one_lt_q⟩, j.2⟩).2.1
  have u := (q R H.set.recAt _ _ (CuspWhittakerModels.has F.eigen) p t v H.set.place).2
  have r' : Roots v (par π) (lr (FunctorialLifts₂.sat F.f) v) := CuspWhittakerModels.roots_of (H.set.recAt.factor p t v _ (CuspWhittakerModels.wa H.set F.eigen) H.set.place) fun g => (congrFun P g).symm
  obtain rfl : β = lr (FunctorialLifts₂.sat F.f) v := Pairs.s_rootsUnique K (Pairs.s_degrees K) p t v _ _ _ _ H.set.place (fun _ _ => rfl) r r'
  rw [conductor, EpsilonFactors₂.artin_congr (G := R t (FunctorialLifts₂.sat F.f)) fun g hg => (Subtype.val_injective.extend_apply (par π) 0 ⟨g, hg⟩).trans (congrFun P _), ← u, EpsilonFactors₂.cond] at e
  obtain rfl : c = 𝔠 v := by
    rw [← Int.natCast_inj, ← d, ← Int.cast_inj (α := ℝ), Int.cast_natCast, ← e]
    exact congrArg _ (Fin.sum_univ_one _)
  exact level_of_place (F := F) k (h.place v)
end LevelsLc

end GeneralLinearForms.LocalBijection
