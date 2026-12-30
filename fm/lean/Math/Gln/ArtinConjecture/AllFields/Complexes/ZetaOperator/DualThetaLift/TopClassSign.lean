import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLift.RationalPoints.Density
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Zeta.DualThetaLift
open Matrix Ch ArtinAllFields.Cx Lc Topology
variable {p n : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] {X : Side p K}
  {S : Set (Pl K)}
variable [NeZero n]

variable (n X) in
theorem relabel_cls : ∃ u : ℤˣ, ∀ (R Y : Type) [CommRing R] (ρ : Representation R (GeneralLinearOver K n) (Y → R)) (mv 𝒮 ℓ σ), IsSoft X.latAct X.good ρ mv 𝒮 ℓ →
    IsSection X.latAct ρ 𝒮 ℓ σ → ∃ y : ((fib K n n).sys (fun γ => ρ γ) 𝒮).Ch,
      (fib K n (n + 1)).cls (X.fund n (n + 1)) ℓ (fun t => Sys.of _ (t.map (relabel n))) σ = (u : ℤ) • (fib K n n).cls (X.fund n n) ℓ (Sys.of _) σ + d y := by
  obtain ⟨g, h, e⟩ := RationalPointClass.exists_push n X
  refine (RationalPointClass.cls_sign h (X.isFund n n)).imp fun u H R Y _ ρ mv 𝒮 ℓ σ s hσ => ?_
  rw [RationalPointClass.cls_push s hσ (RationalPointClass.mor_relabel le_rfl) (X.isFund n (n + 1)).1 h.1 e]
  exact H R Y ρ mv 𝒮 ℓ σ s hσ

theorem bounds_of_rat (lev : IsLev p S) {x : (schwartzZetaFibre n R X S).Ch} (deg : x ∈ DifferentialGrading.X (dimX K n)) (cl : d x = 0)
    (h : ∃ y, d y = Sys.map _ (boundedZetaFibre n R X S) id (ratPts n X S).indicator x) : ∃ y, d y = x := by
  have f := X.isFund n n
  have s := isSoft_schwartzOn_zl (R := R) (X := X) lev (default : SubspaceFlagVertex K n)
  have s' := soft_bdd (R := R) (X := X) lev (default : SubspaceFlagVertex K n)
  have m := RationalPointClass.isMap_rat (n := n) (R := R) (X := X) (S := S)
  have z (Φ : Sys R (GeneralLinearOver K n) (FibreVertex₂ K n) (AdelicLatticeSpace p n S × Mat K n n → R)) : (fib K n n).cls (X.fund n n) (zl X S default) Φ.of 0 = 0 := by
    exact finsum_eq_zero_of_forall_eq_zero fun _ => by simp [← Pi.zero_def]
  obtain ⟨σ, ⟨hσ, w, rfl⟩, -⟩ := f.top s deg cl
  obtain ⟨y, h⟩ := h
  rw [map_add, ← (m.isHom (Fn.valid_sys f.valid s.stable) (Fn.valid_sys f.valid s'.stable)).comm] at h
  generalize Sys.map _ (boundedZetaFibre n R X S) id (ratPts n X S).indicator w = w' at h
  rw [Sys.map, f.desc_cls s hσ (m.isCo (Sys.isCo_of _))] at h
  have e : (ratPts n X S).indicator σ = 0 := (f.top s' (zero_mem _) (map_zero _)).unique
    ⟨RationalPointClass.section_le hσ (fun γ => by rw [RationalPointClass.rat_rep, hσ.inv]) (by simp +contextual), w' - y, by
      rw [map_sub, h]; simp only [Fib.cls, List.map_id, Set.indicator_smul]; abel⟩
    ⟨RationalPointClass.section_le hσ (fun _ => rfl) fun _ _ => rfl, 0, by rw [z]; simp⟩
  suffices σ = 0 from ⟨w, by rw [this, z, zero_add]⟩
  refine funext fun x => by_contra fun ne => ?_
  have c : IsSch _ _ := hσ.cut (zl X S default x)
  have ne := (Set.indicator_of_mem (s := {y | zl X S default y = zl X S default x}) (a := x) rfl σ).trans_ne ne
  obtain ⟨γ, k⟩ := RationalPointClass.dense X lev (y := x.2) (c.sub ne) (((c.smooth {0}ᶜ).preimage (.prodMk_right x.1)).mem_nhds ne)
  exact k (Set.indicator_apply_eq_zero.2 fun _ => Set.indicator_apply_eq_zero.1 (congrFun e _) ⟨γ, rfl⟩)

end ArtinAllFields.Zeta.DualThetaLift
