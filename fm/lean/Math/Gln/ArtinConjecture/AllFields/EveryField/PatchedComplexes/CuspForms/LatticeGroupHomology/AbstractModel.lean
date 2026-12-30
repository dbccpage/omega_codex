import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.LatticeGroupHomology.BaseChange
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.LatticeGroupHomology.ConstantSystem
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.PatchedCuspForms.LatticeGroupHomology
open Ch Function _root_.ArtinAllFields.Cx
open _root_.ArtinAllFields.EF.Op.EulerCycleRatio
open _root_.ArtinAllFieldsProofs.EfAuto.CohomologyComparison (HStable Φstd)
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K O L M : Type} [Field K] [NumberField K] [CommRing O] [Field L] [AddCommGroup M] [Module L M] {X : Side p K}
  {S : Set (Pl K)} {V : Finset (Pl K)} {Q : Pl K → Polynomial O}

theorem rank_eq_rk {Ψ : OrdinaryCoefficientSystem N K O O} (o : Ops fun j : {v // v ∉ V} × Fin N => hecke j.1.1 (j.2 + 1) Ψ) (k) : rank Ψ V Q k = o.rk (fun j => (Q j.1).coeff (j.2 + 1)) k := by
  have e : eigCyc Ψ V Q k = o.eig (fun j => (Q j.1).coeff (j.2 + 1)) k :=
    Set.ext fun z => and_congr_right' (and_congr_right' (by simp only [lift_eq_sub_smul_pow, Prod.forall, Subtype.forall, Finset.mem_coe]))
  rw [rank, e, Submodule.span_image, Submodule.span_eq]; rfl

variable [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[p] O]

theorem bridge {D : HidaTheory.Dat p N O L S} {δ} (h : D.For X δ) {e : O →+* L} (ie : Injective e) (le : S ⊆ V) (τ : Representation L (GeneralLinearOver K N) M) {Φ : M →ₗ[L] GA K N → L}
    (inj : Injective Φ) (sp : Φ.range = .span L ((e ∘ ·) '' D.ps)) (eqv : ∀ γ x a, Φ (τ γ x) a = Φ x ((X.emb γ)⁻¹ * a))
    (φ : {v // v ∉ V} × Fin N → τ.IntertwiningMap τ) (s t : {v // v ∉ V} × Fin N → L) (ne : ∀ j, s j ≠ 0) (val : ∀ j, s j * t j = e ((Q j.1).coeff (j.2 + 1)))
    (hg : ∀ j x, s j • Φ (φ j x) = heckeP j.1.1 (j.2 + 1) (Φ x)) {A}
    (hA : A = .univ ∨ A = ∅ ∧ ∀ σ : Finset ℕ, (∃ j ∈ σ, 0 < j ∧ j < N) → ∃ π : Representation L (AutomorphicCohomology.standardParabolic K N σ) M, (∀ γ, π γ = τ γ) ∧
      ∀ k, ∃ (a : _) (ψ : π.IntertwiningMap π), FreeAlgebra.lift L (fun j => s j * t j) a ≠ 0 ∧ FreeAlgebra.lift L (fun j => s j • (φ j).toLinearMap) a = ψ.toLinearMap ∧ hmap ψ k = 0) (k : ℤ) :
    rank (X.sys D.ps A) V Q k = if 0 ≤ k then Module.finrank L ↥(⨅ j, (hmap (φ j) k.toNat).maxGenEigenspace (t j)) else 0 := by
  let _ := e.toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective O L).2 ie
  have v (A) : (X.sys D.ps A).Valid := valid X A D.left_I
  have w (A) : (X.sys Φ.range A).Valid := valid X A fun f m g => by
    have : Φ.range ≤ Φ.range.comap (LinearMap.funLeft L L (g * ·)) := by
      refine sp.le.trans (Submodule.span_le.2 ?_)
      rintro _ ⟨f, m, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, sp]
      exact Submodule.subset_span ⟨fun a => f (g * a), D.left_I f m g, rfl⟩
    exact (Submodule.mem_comap.1 (this m) :)
  replace eqv (A γ x) : (X.sys Φ.range A).ρ γ (Φ x) = Φ (τ γ x) := (funext (eqv γ x)).symm
  replace hg (j x) : Φ ((s j • (φ j).toLinearMap) x) = heckeP j.1.1 (j.2 + 1) (Φ x) := (map_smul Φ ..).trans (hg j x)
  have hO {A} (hA : A = ∅ ∨ A = .univ) : HStable (X.sys D.ps A) fun j : {v // v ∉ V} × Fin N => heckeP j.1.1 (j.2 + 1) := fun j => isMap_hecke h hA (mt (le ·) j.1.2) _
  have hL {A} (hA : A = ∅ ∨ A = .univ) : HStable (X.sys Φ.range A) fun j : {v // v ∉ V} × Fin N => heckeP j.1.1 (j.2 + 1) := by
    refine fun j => ⟨fun _ _ => rfl, fun _ _ => ⟨?_, ?_⟩, ?_, ?_, fun _ _ f _ z a m => ?_⟩ <;> beta_reduce
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; rw [← map_add, ← hg, ← hg, ← hg, map_add, map_add]
    · rintro r _ ⟨x, rfl⟩; rw [← map_smul, ← hg, ← hg, map_smul, map_smul]
    · rintro γ _ _ _ ⟨x, rfl⟩
      rw [eqv, ← hg, ← hg, eqv]
      exact congrArg Φ ((congrArg (s j • ·) (LinearMap.congr_fun ((φ j).2 γ) x)).trans (map_smul (τ γ) ..).symm)
    · rintro _ _ _ ⟨x, rfl⟩; exact ⟨_, hg j x⟩
    · rw [List.map_id] at m
      rw [show f = 0 from funext fun b => z b (mem_alive_of_empty_or_univ X hA m b), ← Φ.map_zero, ← hg, map_zero, map_zero]; rfl
  have key {A} (hA : A = ∅ ∨ A = .univ) : rank (X.sys D.ps A) V Q k = (ops (w A) (hL hA)).rk (fun j => s j * t j) k ∧
      ∀ a b : {v // v ∉ V} × Fin N, Commute (hecke a.1.1 (a.2 + 1) (X.sys Φ.range A)) (hecke b.1.1 (b.2 + 1) _) := by
    obtain ⟨J, hom, op⟩ := exists_equiv X hA (v A) (w A) sp
    replace op (j) := op _ _ (hO hA j) (hL hA j)
    have o := ops (v A) (hO hA)
    simp only [val]
    refine ⟨(rank_eq_rk o k).trans (o.rk_baseChange _ J hom op (finite h hA k) _).symm, fun a b => LinearMap.ext (J.surjective.forall.2 fun x => ?_)⟩
    simp only [Module.End.mul_apply, ← op]
    exact congrArg J (LinearMap.congr_fun ((commute_hecke h hA (mt (le ·) a.1.2) (mt (le ·) b.1.2) _ _).map (Module.End.baseChangeHom O L _)) x)
  have red : rank (X.sys D.ps A) V Q k = (ops (w .univ) (hL (.inr rfl))).rk (fun j => s j * t j) k := by
    obtain rfl | ⟨rfl, gone⟩ := hA
    · exact (key (.inr rfl)).1
    refine (key (.inl rfl)).1.trans (rk_inner (w _) (hL (.inl rfl)) (w _) (hL (.inr rfl)) (key (.inr rfl)).2 (fun σ m => ?_) k)
    obtain ⟨π, eq, gone⟩ := gone σ m
    have c := ArtinAllFieldsProofs.EfAuto.BarKillsPConst X Φ.range σ (fun γ => (w ∅).sub_act γ []) (w ∅)
    exact absent (ρ := π) ⟨c.act_one, c.act_mul, c.fr_act, c.lin, c.ρ_one, c.ρ_mul, inj, fun _ _ => .rfl, c.null, fun γ x => eq γ ▸ eqv ∅ γ x⟩ hg
      (ArtinAllFieldsProofs.EfAuto.BarKillsPMap X _ σ (hL (.inl rfl)) fun j =>
        have m := hL (.inl rfl) j
        ⟨(m.lin [default] (by simp)).lm.codRestrict _ fun f => m.sub [default] (by simp) f f.2, fun _ => rfl⟩) gone
  rw [red]
  have c := w .univ
  split_ifs with l
  · lift k to ℕ using l
    exact rk_const (fr := Vx.g) ⟨c.act_one, c.act_mul, fun _ _ => rfl, c.lin, c.ρ_one, c.ρ_mul, inj, fun _ _ => .rfl,
      fun _ _ z => funext fun a => z a fun _ _ => .inr (.inr trivial), eqv _⟩ hg (hL (.inr rfl)) default ne φ (fun _ => rfl) k
  · rw [Ops.rk, show Ops.eig _ k _ = ⊥ from eq_bot_iff.2 fun x m => (c.isDifferentialGraded₂.neg k (not_le.1 l)).le m.1, Submodule.map_bot, finrank_bot]

theorem exists_word {ι : Type} {s : ι → L} (ne : ∀ j, s j ≠ 0) (P : MvPolynomial ι L) :
    ∃ a, ∀ (B : Type) [Semiring B] [Algebra L B] (f : MvPolynomial ι L →ₐ[L] B), FreeAlgebra.lift L (fun j => s j • f (.X j)) a = f P := by
  induction P using MvPolynomial.induction_on with
  | C r => exact ⟨algebraMap _ _ r, by simp⟩
  | add _ _ x y => obtain ⟨a, x⟩ := x; obtain ⟨b, y⟩ := y; exact ⟨a + b, fun B _ _ f => by rw [map_add, map_add, x, y]⟩
  | mul_X _ j x => obtain ⟨a, x⟩ := x; exact ⟨a * (s j)⁻¹ • .ι L j, fun B _ _ f => by rw [map_mul, map_mul, x, map_smul, FreeAlgebra.lift_ι_apply, inv_smul_smul₀ (ne j)]⟩

variable (M) in
theorem exists_tens {Γ : Type} [Group Γ] (P : Rep.{0} L Γ) :
    ∃ f : CategoryTheory.End P →ₐ[L] Module.End L (TensorProduct L M P.V), ∀ φ, f φ = φ.hom.toLinearMap.lTensor M :=
  ⟨(Module.End.lTensorAlgHom L P.V M).comp ⟨⟨⟨⟨fun φ => φ.hom.toLinearMap, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ => rfl⟩, fun _ => rfl⟩

end ArtinAllFields.EF.Sh.PatchedCuspForms.LatticeGroupHomology
