import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.GroupRingModules
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.PermutationModules
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.ArithmeticModules
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.CoinducedModule
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.InvolutionIdeal
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.UnramifiedPlaces
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.ReciprocityAtMinusOne
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.SplittingField
import Gln.Functoriality.SmallRank.GaloisCohomology.GreenbergWiles.ArtinImages
section

open scoped Classical
open Function
noncomputable section
set_option linter.style.haveILetI false
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace TateCohomologyHigman
variable {Γ : Type} [Group Γ] [Fintype Γ] {l : ℕ} {d : ModuleIntegerInvariant Γ} {X Y Z M : Type} [AddCommGroup X]
  [Module (IntegralGroupRing₂ Γ) X] [AddCommGroup Y] [Module (IntegralGroupRing₂ Γ) Y] [AddCommGroup Z] [Module (IntegralGroupRing₂ Γ) Z]
  [AddCommGroup M] [Module (IntegralGroupRing₂ Γ) M]

theorem fgZ (h : Module.Finite (IntegralGroupRing₂ Γ) X) : Module.Finite ℤ X := Module.Finite.trans (IntegralGroupRing₂ Γ) X

omit [Fintype Γ] in
theorem fg_inj (f : X →ₗ[IntegralGroupRing₂ Γ] Y) (hf : Injective f) (h : Module.Finite ℤ Y) : Module.Finite ℤ X :=
  Module.Finite.of_injective f.toAddMonoidHom.toIntLinearMap hf

omit [Fintype Γ] in
theorem fg_surj (f : X →ₗ[IntegralGroupRing₂ Γ] Y) (hf : Surjective f) (h : Module.Finite ℤ X) :
    Module.Finite ℤ Y := Module.Finite.of_surjective f.toAddMonoidHom.toIntLinearMap hf

omit [Fintype Γ] in
theorem finL_fg (hl : l ≠ 0) (h : Module.Finite ℤ X) : HasFiniteEllQuotientAndTorsion Γ l X := by
  have t : ∀ (A : Type) [AddCommGroup A], Module.Finite ℤ A → (∀ a : A, l • a = 0) → Finite A :=
    fun A _ _ hA => Module.finite_of_fg_torsion A fun x =>
      ⟨⟨l, mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hl)⟩, by simpa using hA x⟩
  exact ⟨t _ (fg_surj (lS Γ l X).mkQ (Submodule.mkQ_surjective _) h) (lq l),
    t _ (fg_inj (tS Γ l X).subtype Subtype.val_injective h) lt⟩

theorem IsAdditiveOnExact.isAdd (hl : l ≠ 0) (h : IsAdditiveOnExact l d) : Add (Γ := Γ) fun X => hh l d X := by
  refine ⟨fun X Y Z f g hY hf e hg => ?_, fun X _ => h.hfin _ X rfl⟩
  haveI := fgZ hY
  exact h.add f g hf e hg
    (finL_fg hl (Module.Finite.of_injective f.toAddMonoidHom.toIntLinearMap hf))
    (finL_fg hl (Module.Finite.of_surjective g.toAddMonoidHom.toIntLinearMap hg))

omit [Fintype Γ] in
theorem p1_seq (π : X →ₗ[IntegralGroupRing₂ Γ] Y) (tf : ∀ x : X, l • x = 0 → x = 0)
    (hs : ∀ a, ∃ p b, a = π p + l • b) : ∃ (α : tS Γ l Y →ₗ[IntegralGroupRing₂ Γ] P1 l π)
    (β : P1 l π →ₗ[IntegralGroupRing₂ Γ] X ⧸ lS Γ l X), Injective α ∧ Exact α β ∧ Exact β (mq l π) ∧
    Surjective (mq l π) := by
  let α0 : tS Γ l Y →ₗ[IntegralGroupRing₂ Γ] S1 l π := (LinearMap.inr _ X Y ∘ₗ (tS Γ l Y).subtype).codRestrict _
    fun a => mem_S1.2 (by simpa using (mem_tS_iff_smul_eq_zero.1 a.2).symm)
  obtain ⟨β, hβ⟩ := factor (Z := X ⧸ lS Γ l X) (Y := P1 l π) (Submodule.mkQ _)
    ((lS Γ l X).mkQ ∘ₗ LinearMap.fst _ X Y ∘ₗ (S1 l π).subtype) (Submodule.mkQ_surjective _)
    fun x hx => by
      obtain ⟨p, hp, -⟩ := (quotient_mk_eq_iff_exists_smul (x := x) (y := 0)).1 hx
      exact (Submodule.Quotient.mk_eq_zero _).2 (mem_lS_iff_exists_smul.2 ⟨p, by simpa using hp⟩)
  have hβ' : ∀ x, β (Submodule.Quotient.mk x) = Submodule.Quotient.mk x.1.1 := hβ
  refine ⟨Submodule.mkQ _ ∘ₗ α0, β, fun a b h => ?_, fun x => ⟨fun h => ?_, ?_⟩,
    fun x => ⟨fun h => ?_, ?_⟩, fun y => ?_⟩
  · obtain ⟨p, h1, h2⟩ := (quotient_mk_eq_iff_exists_smul (x := α0 a) (y := α0 b)).1 h
    have h1 : l • p = 0 - 0 := h1
    have h2 : π p = a - b := h2
    rw [tf p (by simpa using h1), map_zero] at h2
    exact Subtype.ext (sub_eq_zero.1 h2.symm)
  · obtain ⟨⟨⟨p, a⟩, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [hβ', Submodule.Quotient.mk_eq_zero, mem_lS_iff_exists_smul] at h
    obtain ⟨p0, h⟩ := h
    have h : l • p0 = p := h
    have hx' : π p = l • a := mem_S1.1 hx
    refine ⟨⟨a - π p0, mem_tS_iff_smul_eq_zero.2 (by rw [smul_sub, ← map_nsmul, h, hx', sub_self])⟩, ?_⟩
    refine (quotient_mk_eq_iff_exists_smul.2 ⟨p0, ?_, ?_⟩).symm
    · show l • p0 = p - 0
      rw [h, sub_zero]
    · show π p0 = a - (a - π p0)
      abel
  · rintro ⟨a, rfl⟩
    exact hβ' (α0 a)
  · obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [modEllMap_mk, Submodule.Quotient.mk_eq_zero, mem_lS_iff_exists_smul] at h
    obtain ⟨a, ha⟩ := h
    exact ⟨_, hβ' ⟨(p, a), mem_S1.2 ha.symm⟩⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [hβ', modEllMap_mk, Submodule.Quotient.mk_eq_zero, mem_lS_iff_exists_smul]
    exact ⟨_, (mem_S1.1 x.2).symm⟩
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨p, b, rfl⟩ := hs y
    exact ⟨Submodule.Quotient.mk p, by rw [modEllMap_mk, mk_eq_mk_iff_exists_smul_eq_sub]; exact ⟨-b, by rw [smul_neg]; abel⟩⟩

def Eqv (S : Subgroup Γ) (Y M : Type) [AddCommGroup Y] [Module (IntegralGroupRing₂ Γ) Y] [AddCommGroup M]
    [Module (IntegralGroupRing₂ Γ) M] : AddSubgroup (Y →+ M) where
  carrier := {f | ∀ g ∈ S, ∀ y, f (o g • y) = o g • f y}
  add_mem' := fun hx hy g hg y => by simp [hx g hg, hy g hg]
  zero_mem' := fun g _ y => by simp
  neg_mem' := fun hx g hg y => by simp [hx g hg]

theorem equivariantCount_eq_card (g : Γ) : eg g Y M = Nat.card (Eqv (Subgroup.zpowers g) Y M) := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun f => ⟨fun h k hk y => ?_,
    fun h => h g (Subgroup.mem_zpowers g)⟩)
  obtain ⟨n, rfl⟩ := mem_powers_iff_mem_zpowers.2 hk
  induction n with
  | zero => simp [o1]
  | succ n ih =>
    show f (o (g ^ (n + 1)) • y) = o (g ^ (n + 1)) • f y
    rw [pow_succ', ← oo, h, ← oo]
    exact congrArg _ (ih (Subgroup.npow_mem_zpowers g n))

def pre (S : Subgroup Γ) (M : Type) [AddCommGroup M] [Module (IntegralGroupRing₂ Γ) M] (f : X →ₗ[IntegralGroupRing₂ Γ] Y) :
    Eqv S Y M →+ Eqv S X M where
  toFun φ := ⟨φ.1.comp f.toAddMonoidHom, fun g hg x => by
    show φ.1 (f (o g • x)) = _
    rw [map_smul, φ.2 g hg]; rfl⟩
  map_zero' := rfl
  map_add' _ _ := rfl

omit [Fintype Γ] in
theorem pre_inj (S : Subgroup Γ) (g : Y →ₗ[IntegralGroupRing₂ Γ] Z) (hg : Surjective g) :
    Injective (pre S M g) := fun a b h => Subtype.ext (AddMonoidHom.ext fun z => by
  obtain ⟨y, rfl⟩ := hg z
  exact DFunLike.congr_fun (congrArg Subtype.val h) y)

omit [Fintype Γ] in
theorem pre_desc (S : Subgroup Γ) (g : Y →ₗ[IntegralGroupRing₂ Γ] Z) (hg : Surjective g) (φ : Eqv S Y M)
    (h : ∀ y, g y = 0 → φ.1 y = 0) : ∃ ψ, pre S M g ψ = φ := by
  let ψ := g.toAddMonoidHom.liftOfSurjective hg ⟨φ.1, h⟩
  have hψ : ∀ y, ψ (g y) = φ.1 y := fun y =>
    g.toAddMonoidHom.liftOfRightInverse_comp_apply _ _ ⟨φ.1, h⟩ y
  refine ⟨⟨ψ, fun k hk z => ?_⟩, Subtype.ext (AddMonoidHom.ext hψ)⟩
  obtain ⟨y, rfl⟩ := hg z
  rw [← map_smul, hψ, hψ, φ.2 k hk]

theorem eqv_mul (hl : l.Prime) {S : Subgroup Γ} (hM : HigmanCriterion S M) (f : X →ₗ[IntegralGroupRing₂ Γ] Y)
    (g : Y →ₗ[IntegralGroupRing₂ Γ] Z) (hY : ∀ y : Y, l • y = 0) (hf : Injective f) (e : Exact f g)
    (hg : Surjective g) :
    Nat.card (Eqv S Y M) = Nat.card (Eqv S Z M) * Nat.card (Eqv S X M) := by
  refine card_eq_mul_of_shortExact₃ (pre S M g) (pre S M f) (pre_inj S g hg) (fun φ => ⟨fun h => ?_, ?_⟩) fun φ => ?_
  · refine pre_desc S g hg φ fun y hy => ?_
    obtain ⟨x, rfl⟩ := (e y).1 hy
    exact DFunLike.congr_fun (congrArg Subtype.val h) x
  · rintro ⟨ψ, rfl⟩
    refine Subtype.ext (AddMonoidHom.ext fun x => ?_)
    show ψ.1 (g (f x)) = 0
    rw [e.apply_apply_eq_zero, map_zero]
  · obtain ⟨r, hr⟩ := retr hl hY f.toAddMonoidHom hf
    have hr : ∀ x, r (f x) = x := hr
    obtain ⟨θ, hθ⟩ := hM
    refine ⟨⟨{ toFun := fun y => ∑ k : S, o (k : Γ) • θ (φ.1 (r (o (k : Γ)⁻¹ • y)))
               map_zero' := by simp
               map_add' := fun a b => by simp [Finset.sum_add_distrib] }, fun h hh y => ?_⟩,
      Subtype.ext (AddMonoidHom.ext fun x => ?_)⟩
    · show ∑ k : S, _ = o h • ∑ k : S, _
      rw [Finset.smul_sum, ← Equiv.sum_comp (Equiv.mulLeft (⟨h, hh⟩ : S))]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [← mul_smul, mul_assoc, ← map_mul]
    · show ∑ k : S, o (k : Γ) • θ (φ.1 (r (o (k : Γ)⁻¹ • f x))) = φ.1 x
      rw [← hθ (φ.1 x)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← f.map_smul, hr, φ.2 _ (S.inv_mem k.2)]

theorem equivariantCount_eq_quotient (g : Γ) (hM : ∀ m : M, l • m = 0) : eg g Y M = eg g (Y ⧸ lS Γ l Y) M := by
  rw [equivariantCount_eq_card, equivariantCount_eq_card]
  refine (Nat.card_eq_of_bijective (pre _ M (lS Γ l Y).mkQ)
    ⟨pre_inj _ _ (Submodule.mkQ_surjective _), fun φ =>
      pre_desc _ _ (Submodule.mkQ_surjective _) φ fun y hy => ?_⟩).symm
  obtain ⟨z, rfl⟩ := mem_lS_iff_exists_smul.1 ((Submodule.Quotient.mk_eq_zero _).1 hy)
  rw [map_nsmul, hM]

theorem equivariantCount_ne_zero (g : Γ) [Finite Y] [Finite M] : eg g Y M ≠ 0 := by
  haveI : Finite (Y →+ M) := DFunLike.finite _
  rw [equivariantCount_eq_card]
  exact Nat.card_pos.ne'

theorem equivariantCount_isAdditiveOnExact (hl : l.Prime) [Finite M] (hM : ∀ m : M, l • m = 0) (g : Γ) (hg : ¬ l ∣ orderOf g)
    (p : ℕ) : IsAdditiveOnExact (Γ := Γ) l fun Y _ _ => ((eg g Y M).factorization p : ℤ) := by
  intro X Y Z _ _ _ _ _ _ f k _ hY hf e hk
  haveI := Finite.of_injective f hf
  haveI := Finite.of_surjective k hk
  have := eqv_mul hl (higmanCriterion_of_not_dvd_card₂ hl (S := Subgroup.zpowers g) (by rwa [Nat.card_zpowers]) hM)
    f k hY hf e hk
  rw [← equivariantCount_eq_card, ← equivariantCount_eq_card, ← equivariantCount_eq_card] at this
  simp only [this, Nat.factorization_mul (equivariantCount_ne_zero g) (equivariantCount_ne_zero g), Finsupp.add_apply]
  push_cast
  ring

end TateCohomologyHigman
open TateCohomologyHigman

theorem euler : T.Euler := by
  intro l Γ _ _ A E M _ _ _ _ _ _ _ m n φ j π hl hM hE hj h0 hdiv htf hπ heu
  have tfp : ∀ (k : ℕ) (x : Fin k → IntegralGroupRing₂ Γ), l • x = 0 → x = 0 := fun k x hx =>
    funext fun i => groupRing_eq_zero_of_nsmul_eq_zero hl.ne_zero _ (congrFun hx i)
  have fp : ∀ k : ℕ, HasFiniteEllQuotientAndTorsion Γ l (Fin k → IntegralGroupRing₂ Γ) := fun k => finL_fg hl.ne_zero (fgZ (Γ := Γ) inferInstance)
  have fΛ : HasFiniteEllQuotientAndTorsion Γ l (IntegralGroupRing₂ Γ) := finL_fg hl.ne_zero (fgZ (Γ := Γ) inferInstance)
  have fE : HasFiniteEllQuotientAndTorsion Γ l E := finL_fg hl.ne_zero (fgZ hE)
  have fR : HasFiniteEllQuotientAndTorsion Γ l (LinearMap.range φ) := finL_fg hl.ne_zero (fg_inj
    (LinearMap.range φ).subtype Subtype.val_injective (fgZ (Γ := Γ) inferInstance))
  let j' : E →ₗ[IntegralGroupRing₂ Γ] LinearMap.ker φ := j.codRestrict _ h0
  have hj' : Injective j' := fun _ _ e => hj (congrArg Subtype.val e)
  have e1 := LinearMap.exact_map_mkQ_range j'
  have e2 : Exact (LinearMap.ker φ).subtype φ.rangeRestrict := fun a =>
    ⟨fun h => ⟨⟨a, congrArg Subtype.val h⟩, rfl⟩, by rintro ⟨a, rfl⟩; exact Subtype.ext a.2⟩
  have hQ : ∀ d : ModuleIntegerInvariant Γ, IsAdditiveOnExact l d → HasFiniteEllQuotientAndTorsion Γ l (LinearMap.ker φ ⧸ LinearMap.range j') ∧
      hh l d (LinearMap.ker φ ⧸ LinearMap.range j') = 0 := fun d hd => by
    refine hd.hsub (fun x => ?_) fun x hx => ?_
    · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨e, a, ha, h⟩ := hdiv x x.2
      refine ⟨Submodule.Quotient.mk ⟨a, ha⟩, ?_⟩
      rw [← Submodule.mkQ_apply, ← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.eq]
      refine ⟨-e, Subtype.ext ?_⟩
      show j (-e) = l • a - x
      rw [h, map_neg]; abel
    · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [← Submodule.mkQ_apply, ← map_nsmul, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero] at hx
      obtain ⟨e, he⟩ := hx
      obtain ⟨e', he'⟩ := htf x e (congrArg Subtype.val he).symm
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨e', Subtype.ext he'⟩
  have fQ := (hQ (fun _ _ _ => 0) (by intros _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; rfl)).1
  have fK := fE.mid j' _ hj' e1 (Submodule.mkQ_surjective _) fQ
  have fA := fK.mid _ _ Subtype.val_injective e2 φ.surjective_rangeRestrict fR
  obtain ⟨α, β, s1, s2, s3, s4⟩ := p1_seq π (tfp n) hπ
  haveI := fA.1
  haveI := fA.2
  haveI := (fp n).1
  haveI := (fp m).1
  haveI := fΛ.1
  haveI : Finite (P1 l π) := fin_mid α.toAddMonoidHom β.toAddMonoidHom s2
  refine ⟨this, fun g hg => ?_⟩
  rw [equivariantCount_eq_quotient (Y := Fin m → IntegralGroupRing₂ Γ) g hM, equivariantCount_eq_quotient (Y := Fin n → IntegralGroupRing₂ Γ) g hM, equivariantCount_eq_quotient (Y := IntegralGroupRing₂ Γ) g hM]
  refine Nat.eq_of_factorization_eq (mul_ne_zero (equivariantCount_ne_zero g) (equivariantCount_ne_zero g))
    (mul_ne_zero (equivariantCount_ne_zero g) (equivariantCount_ne_zero g)) fun p => ?_
  simp only [Nat.factorization_mul (equivariantCount_ne_zero g) (equivariantCount_ne_zero g), Finsupp.add_apply]
  have hd := equivariantCount_isAdditiveOnExact hl hM g hg p
  have key : ∀ d : ModuleIntegerInvariant Γ, IsAdditiveOnExact l d → d ((Fin m → IntegralGroupRing₂ Γ) ⧸ lS Γ l (Fin m → IntegralGroupRing₂ Γ)) + d (P1 l π) =
      d ((Fin n → IntegralGroupRing₂ Γ) ⧸ lS Γ l (Fin n → IntegralGroupRing₂ Γ)) + d (IntegralGroupRing₂ Γ ⧸ lS Γ l (IntegralGroupRing₂ Γ)) := fun d hd => by
    have a1 : hh l d ((Fin m → IntegralGroupRing₂ Γ) ⧸ LinearMap.range φ) = hh l d E + hh l d (IntegralGroupRing₂ Γ) :=
      heu _ (hd.isAdd hl.ne_zero)
    have a2 := hd.add j' _ hj' e1 (Submodule.mkQ_surjective _) fE fQ
    have a3 := hd.add _ _ Subtype.val_injective e2 φ.surjective_rangeRestrict fK fR
    have a4 := hd.add _ _ Subtype.val_injective (LinearMap.exact_subtype_mkQ (LinearMap.range φ))
      (Submodule.mkQ_surjective _) fR (finL_fg hl.ne_zero (fgZ (Γ := Γ) inferInstance))
    have a5 := (hQ d hd).2
    have b1 := hd.additive_range_of_injective _ s1 p1l
    have b2 := hd.mid _ _ s2 p1l
    have b3 := hd.mid _ _ s3 (lq l)
    have b4 := hd.additive_range_of_surjective _ s4 (lq l)
    haveI : Subsingleton (tS Γ l (Fin m → IntegralGroupRing₂ Γ)) := ⟨fun a b => Subtype.ext
      ((tfp _ _ (mem_tS_iff_smul_eq_zero.1 a.2)).trans (tfp _ _ (mem_tS_iff_smul_eq_zero.1 b.2)).symm)⟩
    haveI : Subsingleton (tS Γ l (IntegralGroupRing₂ Γ)) := ⟨fun a b => Subtype.ext
      ((groupRing_eq_zero_of_nsmul_eq_zero hl.ne_zero a.1 (mem_tS_iff_smul_eq_zero.1 a.2)).trans (groupRing_eq_zero_of_nsmul_eq_zero hl.ne_zero b.1 (mem_tS_iff_smul_eq_zero.1 b.2)).symm)⟩
    have c1 : hh l d (Fin m → IntegralGroupRing₂ Γ) = d ((Fin m → IntegralGroupRing₂ Γ) ⧸ lS Γ l (Fin m → IntegralGroupRing₂ Γ)) := by
      unfold hh; rw [hd.sub (tS Γ l (Fin m → IntegralGroupRing₂ Γ)), sub_zero]
    have c2 : hh l d (IntegralGroupRing₂ Γ) = d (IntegralGroupRing₂ Γ ⧸ lS Γ l (IntegralGroupRing₂ Γ)) := by
      unfold hh; rw [hd.sub (tS Γ l (IntegralGroupRing₂ Γ)), sub_zero]
    have c3 : hh l d A = d (A ⧸ lS Γ l A) - d (tS Γ l A) := rfl
    omega
  exact_mod_cast key _ hd

end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped Classical TensorProduct
open Function
noncomputable section
set_option linter.style.haveILetI false
namespace PolarisedDeformation.GreenbergWilesCohomology.TateCohomologyHigman

theorem local_zmod {l : ℕ} (hl : l.Prime) (k : ℕ) : IsLocalRing (ZMod (l ^ (k + 1))) := by
  haveI : Fact (1 < l ^ (k + 1)) := ⟨Nat.one_lt_pow k.succ_ne_zero hl.one_lt⟩
  have u : ∀ n : ℤ, ¬ (l : ℤ) ∣ n → IsUnit (n : ZMod (l ^ (k + 1))) := fun n hn => by
    rw [ZMod.coe_int_isUnit_iff_isCoprime]
    push_cast
    exact ((Nat.prime_iff_prime_int.1 hl).coprime_iff_not_dvd.2 hn).pow_left
  refine .of_isUnit_or_isUnit_one_sub_self fun a => ?_
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective a
  by_cases h : (l : ℤ) ∣ n
  · right
    have := u (1 - n) fun h' => (Nat.prime_iff_prime_int.1 hl).not_dvd_one (by
      simpa using dvd_add h' h)
    simpa using this
  · exact Or.inl (u n h)

theorem red_free {l k : ℕ} (hl : l.Prime) (P : Type) [AddCommGroup P]
    [Module (ZMod (l ^ (k + 1))) P] [Module.Free (ZMod (l ^ (k + 1))) P]
    [Module.Finite (ZMod (l ^ (k + 1))) P] :
    ∃ τ : P →+ (Fin (Module.finrank (ZMod (l ^ (k + 1))) P) → ZMod l), Surjective τ ∧
      ∀ p, τ p = 0 ↔ ∃ p', p = l • p' := by
  haveI : Fact (1 < l ^ (k + 1)) := ⟨Nat.one_lt_pow k.succ_ne_zero hl.one_lt⟩
  let b := Module.finBasis (ZMod (l ^ (k + 1))) P
  let c := ZMod.castHom (dvd_pow_self l k.succ_ne_zero) (ZMod l)
  refine ⟨(c.toAddMonoidHom.compLeft _).comp b.equivFun.toLinearMap.toAddMonoidHom, fun v => ?_,
    fun p => ⟨fun h => ?_, ?_⟩⟩
  · choose w hw using fun i => ZMod.castHom_surjective (dvd_pow_self l k.succ_ne_zero) (v i)
    refine ⟨b.equivFun.symm w, funext fun i => ?_⟩
    show c (b.equivFun (b.equivFun.symm w) i) = _
    rw [LinearEquiv.apply_symm_apply, hw]
  · have : ∀ i, ∃ s, b.equivFun p i = l • s := fun i => by
      have h1 : c (b.equivFun p i) = 0 := congrFun h i
      obtain ⟨n, hn⟩ := ZMod.intCast_surjective (b.equivFun p i)
      rw [← hn, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
      obtain ⟨m, rfl⟩ := h1
      exact ⟨m, by rw [← hn]; simp⟩
    choose s hs using this
    refine ⟨b.equivFun.symm s, b.equivFun.injective ?_⟩
    rw [map_nsmul, LinearEquiv.apply_symm_apply]
    exact funext hs
  · rintro ⟨p', rfl⟩
    rw [map_nsmul]
    funext i
    simp

theorem trace_idem {l k : ℕ} (hl : l.Prime) {L V : Type} [AddCommGroup L] [Module.Free ℤ L]
    [Module.Finite ℤ L] [AddCommGroup V] (e : L →ₗ[ℤ] L)
    (he : ∀ x, ∃ y, e (e x) = e x + l ^ (k + 1) • y) (s : L →+ V) (hs : Surjective s)
    (hk : ∀ x, s x = 0 ↔ ∃ y, e x = l • y) :
    ∃ r : ℕ, Nat.card V = l ^ r ∧ ((LinearMap.trace ℤ L e : ℤ) : ZMod (l ^ (k + 1))) = r := by
  haveI : Fact (1 < l ^ (k + 1)) := ⟨Nat.one_lt_pow k.succ_ne_zero hl.one_lt⟩
  haveI := local_zmod hl k
  let R := ZMod (l ^ (k + 1))
  let c : L →ₗ[ℤ] R ⊗[ℤ] L := TensorProduct.mk ℤ R L 1
  have hc : Surjective c := TensorProduct.mk_surjective ℤ L R ZMod.intCast_surjective
  have hq : ∀ n : R ⊗[ℤ] L, l ^ (k + 1) • n = 0 := fun n => by
    rw [← Nat.cast_smul_eq_nsmul R, ZMod.natCast_self, zero_smul]
  have hc0 : ∀ x, c x = 0 → ∃ y, x = l • y := fun x hx => by
    let b := Module.Free.chooseBasis ℤ L
    have : ∀ i, ∃ s, b.equivFun x i = l • s := fun i => by
      have h1 : (b.baseChange R).repr ((1 : R) ⊗ₜ x) i = 0 := by
        rw [show (1 : R) ⊗ₜ[ℤ] x = 0 from hx]; simp
      rw [Module.Basis.baseChange_repr_tmul, zsmul_one, ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
      obtain ⟨m, hm⟩ := h1
      exact ⟨l ^ k * m, by rw [Module.Basis.equivFun_apply, hm]; push_cast; simp; ring⟩
    choose s hs using this
    refine ⟨b.equivFun.symm s, b.equivFun.injective ?_⟩
    rw [map_nsmul, LinearEquiv.apply_symm_apply]
    exact funext hs
  let E := e.baseChange R
  have hE : ∀ x, E (c x) = c (e x) := fun x => rfl
  have hEE : ∀ n, E (E n) = E n := fun n => by
    obtain ⟨x, rfl⟩ := hc n
    obtain ⟨y, hy⟩ := he x
    rw [hE, hE, hy, map_add, map_nsmul, hq, add_zero]
  have hid : IsIdempotentElem E := LinearMap.ext hEE
  have hP := LinearMap.IsIdempotentElem.isProj_range E hid
  haveI : Module.Projective R (LinearMap.range E) := Module.Projective.of_split
    (LinearMap.range E).subtype hP.codRestrict (LinearMap.ext hP.codRestrict_apply_cod)
  let κ : R ⊗[ℤ] L →ₗ[R] LinearMap.ker E := (LinearMap.id - E).codRestrict _ fun n => by
    simp [hEE]
  have hκ : ∀ n : LinearMap.ker E, κ n = n := fun n => Subtype.ext (by
    show n.1 - E n = n.1
    rw [show E n = 0 from n.2, sub_zero])
  haveI : Module.Projective R (LinearMap.ker E) := Module.Projective.of_split
    (LinearMap.ker E).subtype κ (LinearMap.ext hκ)
  haveI : Module.Finite R (LinearMap.ker E) := Module.Finite.of_surjective κ fun n => ⟨_, hκ n⟩
  haveI : Module.Free R (LinearMap.ker E) :=
    Module.free_of_flat_of_isLocalRing (R := R) (P := LinearMap.ker E)
  haveI : Module.Free R (LinearMap.range E) :=
    Module.free_of_flat_of_isLocalRing (R := R) (P := LinearMap.range E)
  obtain ⟨τ, hτ, hτ0⟩ := red_free (k := k) hl (LinearMap.range E)
  refine ⟨Module.finrank R (LinearMap.range E), ?_, ?_⟩
  · let t := τ.comp (E.rangeRestrict.toAddMonoidHom.comp c.toAddMonoidHom)
    have ht : Surjective t := hτ.comp (E.surjective_rangeRestrict.comp hc)
    have hker : s.ker = t.ker := by
      ext x
      rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, hk]
      show _ ↔ τ (E.rangeRestrict (c x)) = 0
      rw [hτ0]
      constructor
      · rintro ⟨y, hy⟩
        refine ⟨E.rangeRestrict (c y), Subtype.ext ?_⟩
        show E (c x) = l • E (c y)
        rw [← hEE, hE, hy, map_nsmul, map_nsmul]
      · rintro ⟨p, hp⟩
        have h1 : c (e x) = l • p.1 := congrArg Subtype.val hp
        obtain ⟨y, hy⟩ := hc p.1
        obtain ⟨z, hz⟩ := hc0 (e x - l • y) (by rw [map_sub, map_nsmul, hy, h1, sub_self])
        exact ⟨y + z, by rw [smul_add, ← hz]; abel⟩
    have h1 := AddSubgroup.index_ker s
    have h2 := AddSubgroup.index_ker t
    rw [AddMonoidHom.range_eq_top.2 hs, AddSubgroup.card_top] at h1
    rw [AddMonoidHom.range_eq_top.2 ht, AddSubgroup.card_top, Nat.card_fun, Nat.card_zmod,
      Nat.card_fin] at h2
    rw [← h1, hker, h2]
  · rw [← hP.trace, LinearMap.trace_baseChange]; rfl

end PolarisedDeformation.GreenbergWilesCohomology.TateCohomologyHigman
end
end
section

open scoped Classical
open Function
noncomputable section
set_option linter.style.haveILetI false
namespace PolarisedDeformation.GreenbergWilesCohomology.TateCohomologyHigman
variable {Γ : Type} [Group Γ] [Fintype Γ] {l : ℕ} {X Y F : Type} [AddCommGroup X]
  [Module (IntegralGroupRing₂ Γ) X] [AddCommGroup Y] [Module (IntegralGroupRing₂ Γ) Y] [AddCommGroup F] [Module (IntegralGroupRing₂ Γ) F]

def toLin (f : X →+ Y) (h : ∀ (g : Γ) x, f (o g • x) = o g • f x) : X →ₗ[IntegralGroupRing₂ Γ] Y where
  toFun := f
  map_add' := f.map_add
  map_smul' := fun r x => by
    induction r using MonoidAlgebra.induction_on with
    | of g => exact h g x
    | add a b ha hb => simp only [add_smul, map_add, ha, hb, RingHom.id_apply]
    | smul n a ha => simp only [smul_assoc, map_zsmul, ha, RingHom.id_apply]

def Fix (H : Subgroup Γ) (Y : Type) [AddCommGroup Y] [Module (IntegralGroupRing₂ Γ) Y] : AddSubgroup Y where
  carrier := {y | ∀ g ∈ H, o g • y = y}
  add_mem' := fun hx hy g hg => by rw [smul_add, hx g hg, hy g hg]
  zero_mem' := fun g _ => smul_zero _
  neg_mem' := fun hx g hg => by rw [smul_neg, hx g hg]

theorem exists_e (hl : l.Prime) (hY : ∀ y : Y, l • y = 0) (h : SatisfiesHigmanCriterion Γ Y)
    [Module.Projective (IntegralGroupRing₂ Γ) F] (s : F →ₗ[IntegralGroupRing₂ Γ] Y) (hs : Surjective s) (k : ℕ) :
    ∃ e : F →ₗ[IntegralGroupRing₂ Γ] F, (∀ x, s (e x) = s x) ∧ (∀ x, s x = 0 → ∃ y, e x = l • y) ∧
      ∀ x, ∃ y, e (e x) = e x + l ^ (k + 1) • y := by
  induction k with
  | zero =>
    obtain ⟨s', hs'⟩ := factor (lS Γ l F).mkQ s (Submodule.mkQ_surjective _) fun x hx => by
      obtain ⟨z, rfl⟩ := mem_lS_iff_exists_smul.1 ((Submodule.Quotient.mk_eq_zero _).1 hx)
      rw [map_nsmul, hY]
    obtain ⟨σ, hσ⟩ := sect hl (lq l) s'.toAddMonoidHom fun y => by
      obtain ⟨x, rfl⟩ := hs y
      exact ⟨_, hs' x⟩
    have hσ : ∀ y, s' (σ y) = y := hσ
    obtain ⟨θ, hθ⟩ := h
    let t : Y →ₗ[IntegralGroupRing₂ Γ] F ⧸ lS Γ l F := toLin
      { toFun := fun y => ∑ g : Γ, o g • σ (θ (o g⁻¹ • y))
        map_zero' := by simp
        map_add' := fun a b => by simp [Finset.sum_add_distrib] } fun h y => by
      show ∑ k : Γ, _ = o h • ∑ k : Γ, _
      rw [Finset.smul_sum, ← Equiv.sum_comp (Equiv.mulLeft h)]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [← mul_smul, mul_assoc, ← map_mul]
    have ht : ∀ y, s' (t y) = y := fun y => by
      show s' (∑ g : Γ, o g • σ (θ (o g⁻¹ • y))) = y
      simp only [map_sum, map_smul, hσ, hθ]
    obtain ⟨e, he⟩ := Module.projective_lifting_property (lS Γ l F).mkQ (t ∘ₗ s)
      (Submodule.mkQ_surjective _)
    have he : ∀ x, (lS Γ l F).mkQ (e x) = t (s x) := LinearMap.congr_fun he
    have h1 : ∀ x, s (e x) = s x := fun x => by rw [← hs', he, ht]
    have h2 : ∀ x, s x = 0 → ∃ y, e x = l • y := fun x hx => by
      have := he x
      rw [hx, map_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_lS_iff_exists_smul] at this
      exact this.imp fun _ => Eq.symm
    refine ⟨e, h1, h2, fun x => ?_⟩
    obtain ⟨y, hy⟩ := h2 (e x - x) (by rw [map_sub, h1, sub_self])
    exact ⟨y, by rw [zero_add, pow_one, ← hy, map_sub]; abel⟩
  | succ k ih =>
    obtain ⟨e, h1, h2, h3⟩ := ih
    let e : Module.End (IntegralGroupRing₂ Γ) F := e
    let n : Module.End (IntegralGroupRing₂ Γ) F := e * e - e
    have hn : ∀ x, ∃ y, n x = l ^ (k + 1) • y := fun x => (h3 x).imp fun y hy => by
      show e (e x) - e x = _
      exact sub_eq_iff_eq_add'.2 hy
    let e' : Module.End (IntegralGroupRing₂ Γ) F := 3 • (e * e) - 2 • (e * e * e)
    have he' : ∀ x, e' x = 3 • e (e x) - 2 • e (e (e x)) := fun _ => rfl
    have key : e' * e' = e' + n * n * (4 • n - 3 • 1) := by
      simp only [e', n]
      noncomm_ring
    have h1 : ∀ x, s (e x) = s x := h1
    refine ⟨e', fun x => ?_, fun x hx => ?_, fun x => ?_⟩
    · rw [he', map_sub, map_nsmul, map_nsmul, h1, h1, h1, h1, h1]; abel
    · obtain ⟨y, hy⟩ := h2 x hx
      have hy : e x = l • y := hy
      exact ⟨3 • e y - 2 • e (e y), by
        rw [he', hy, map_nsmul, map_nsmul, smul_sub, smul_comm l 3, smul_comm l 2]⟩
    · obtain ⟨y, hy⟩ := hn ((4 • n - 3 • 1 : Module.End (IntegralGroupRing₂ Γ) F) x)
      obtain ⟨z, hz⟩ := hn y
      refine ⟨l ^ k • z, ?_⟩
      have : e' (e' x) = e' x + n (n ((4 • n - 3 • 1 : Module.End (IntegralGroupRing₂ Γ) F) x)) :=
        LinearMap.congr_fun key x
      rw [this, hy, map_nsmul, hz, smul_smul, smul_smul]
      congr 2
      ring

theorem char_aux (hl : l.Prime) (hY : ∀ y : Y, l • y = 0) (h : SatisfiesHigmanCriterion Γ Y)
    [Module.Projective (IntegralGroupRing₂ Γ) F] (fr : Module.Free ℤ F) (fi : Module.Finite ℤ F)
    (tf : ∀ x : F, l • x = 0 → x = 0) (s : F →ₗ[IntegralGroupRing₂ Γ] Y) (hs : Surjective s) (k : ℕ) :
    ∃ χ : Γ → ZMod (l ^ (k + 1)), ∀ H : Subgroup Γ, ∃ r : ℕ, Nat.card (Fix H Y) = l ^ r ∧
      ∑ g : H, χ g = Nat.card H * r := by
  obtain ⟨e, h1, h2, h3⟩ := exists_e hl hY h s hs k
  let ρ : Γ → F →ₗ[ℤ] F := fun g =>
    ((DistribSMul.toAddMonoidHom F (o g)).comp e.toAddMonoidHom).toIntLinearMap
  refine ⟨fun g => (LinearMap.trace ℤ F (ρ g) : ℤ), fun H => ?_⟩
  let L : Submodule ℤ F := (Fix H F).toIntSubmodule
  have tfk : ∀ (j : ℕ) (x : F), l ^ j • x = 0 → x = 0 := fun j => by
    induction j with
    | zero => simp
    | succ j ih => exact fun x hx => tf _ (ih _ (by rwa [pow_succ, mul_smul] at hx))
  have sat : ∀ (j : ℕ) (x : F), l ^ j • x ∈ L → x ∈ L := fun j x hx g hg =>
    sub_eq_zero.1 (tfk j _ (by rw [smul_sub, ← sn, hx g hg, sub_self]))
  have hL : ∀ x ∈ L, e.toAddMonoidHom.toIntLinearMap x ∈ L := fun x hx g hg => by
    show o g • e x = e x
    rw [← map_smul, hx g hg]
  let eL : L →ₗ[ℤ] L := e.toAddMonoidHom.toIntLinearMap.restrict hL
  have heL : ∀ x, (eL x : F) = e x := fun _ => rfl
  let sL : L →+ Fix H Y :=
    { toFun := fun x => ⟨s x, fun g hg => by rw [← map_smul, x.2 g hg]⟩
      map_zero' := Subtype.ext (map_zero s)
      map_add' := fun a b => Subtype.ext (map_add s _ _) }
  obtain ⟨r, hr, htr⟩ := trace_idem (k := k) hl eL (fun x => by
      obtain ⟨y, hy⟩ := h3 x
      have : l ^ (k + 1) • y ∈ L := by
        rw [← sub_eq_iff_eq_add'.2 hy]
        exact L.sub_mem (eL (eL x)).2 (eL x).2
      exact ⟨⟨y, sat _ _ this⟩, Subtype.ext hy⟩) sL (fun y => by
      obtain ⟨b, hb⟩ := (higmanCriterion_of_satisfiesHigman h H).h0 y y.2
      obtain ⟨x, rfl⟩ := hs b
      exact ⟨⟨GroupRingNormElement₂ H • x, fun g hg => of_smul_normElement_smul₂ hg x⟩, Subtype.ext (by rw [hb, ← map_smul]; rfl)⟩)
    (fun x => ⟨fun hx => by
      obtain ⟨y, hy⟩ := h2 x (congrArg Subtype.val hx)
      have : l ^ 1 • y ∈ L := by rw [pow_one, ← hy]; exact (eL x).2
      exact ⟨⟨y, sat _ _ this⟩, Subtype.ext hy⟩, fun ⟨y, hy⟩ => Subtype.ext (by
      have hy : e x = l • (y : F) := congrArg Subtype.val hy
      show s x = 0
      rw [← h1, hy, map_nsmul, hY])⟩)
  refine ⟨r, hr, ?_⟩
  have hN : ∀ x, (∑ g : H, ρ g) x = GroupRingNormElement₂ H • e x := fun x => by
    rw [LinearMap.sum_apply, nm_smul]; rfl
  have hm : ∀ x, (∑ g : H, ρ g) x ∈ L := fun x g hg => by rw [hN, of_smul_normElement_smul₂ hg]
  have t1 := LinearMap.trace_restrict_eq_of_forall_mem L _ hm
  have t2 : (∑ g : H, ρ g).restrict (fun x _ => hm x) = Nat.card H • eL :=
    LinearMap.ext fun x => Subtype.ext (by
      show (∑ g : H, ρ g) x = Nat.card H • e x
      rw [hN]; exact normElement_smul_of_fixed₂ (eL x).2)
  rw [t2, map_nsmul, map_sum] at t1
  rw [← htr, ← Int.cast_sum, ← t1]
  simp

theorem char_mod (hl : l.Prime) [Finite Y] (hY : ∀ y : Y, l • y = 0) (h : SatisfiesHigmanCriterion Γ Y) (k : ℕ) :
    ∃ χ : Γ → ZMod (l ^ (k + 1)), ∀ H : Subgroup Γ, ∃ r : ℕ, Nat.card (Fix H Y) = l ^ r ∧
      ∑ g : H, χ g = Nat.card H * r := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin' (IntegralGroupRing₂ Γ) Y
  exact char_aux hl hY h (inferInstanceAs (Module.Free ℤ (Fin n → IntegralGroupRing₂ Γ)))
    (fgZ (Γ := Γ) inferInstance) (fun x hx => funext fun i => groupRing_eq_zero_of_nsmul_eq_zero hl.ne_zero _ (congrFun hx i))
    s hs k

theorem sum_zero {A : Type} [AddCommGroup A] (δ : Γ → A)
    (h : ∀ z : Γ, ∑ g : Subgroup.zpowers z, δ g = 0) : ∑ g, δ g = 0 := by
  haveI := Fintype.ofFinite (Subgroup Γ)
  have key : ∀ H : Subgroup Γ, ∑ g with Subgroup.zpowers g = H, δ g = 0 := by
    intro H
    induction H using WellFoundedLT.induction with
    | ind H ih =>
    by_cases hH : ∃ z, Subgroup.zpowers z = H
    · obtain ⟨z, rfl⟩ := hH
      have h1 := h z
      rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ Subgroup.zpowers z)) (by simp) δ,
        ← Finset.sum_fiberwise _ Subgroup.zpowers, Finset.sum_eq_single (Subgroup.zpowers z)] at h1
      · rw [← h1]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun e => ⟨e ▸ Subgroup.mem_zpowers g, e⟩, fun e => e.2⟩
      · intro K _ hK
        by_cases hle : K ≤ Subgroup.zpowers z
        · rw [← ih K (lt_of_le_of_ne hle hK)]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext g
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun e => e.2, fun e => ⟨hle (e ▸ Subgroup.mem_zpowers g), e⟩⟩
        · refine Finset.sum_eq_zero fun g hg => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
          exact absurd (hg.2 ▸ (Subgroup.zpowers_le).2 hg.1) hle
      · simp
    · exact Finset.sum_eq_zero fun g hg => absurd ⟨g, (Finset.mem_filter.1 hg).2⟩ hH
  rw [← Finset.sum_fiberwise _ Subgroup.zpowers]
  exact Finset.sum_eq_zero fun H _ => key H

end PolarisedDeformation.GreenbergWilesCohomology.TateCohomologyHigman
end
end
section

open scoped Classical
open Function
noncomputable section
set_option linter.style.haveILetI false
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace TateCohomologyHigman
variable {Γ : Type} [Group Γ] [Fintype Γ] {l : ℕ} {X M Y Y' : Type} [AddCommGroup X]
  [Module (IntegralGroupRing₂ Γ) X] [AddCommGroup M] [Module (IntegralGroupRing₂ Γ) M] [AddCommGroup Y] [Module (IntegralGroupRing₂ Γ) Y]
  [AddCommGroup Y'] [Module (IntegralGroupRing₂ Γ) Y']

theorem fix_pow (hl : l.Prime) (hY : ∀ y : Y, l • y = 0) (h : SatisfiesHigmanCriterion Γ Y) (Q Z' Z : Subgroup Γ)
    (hQ : IsPGroup l Q) (hZ' : ¬ l ∣ Nat.card Z') (hc : ∀ a ∈ Q, ∀ b ∈ Z', a * b = b * a)
    (hZ : Z = Q ⊔ Z') : Nat.card (Fix Z' Y) = Nat.card (Fix Z Y) ^ Nat.card Q := by
  let a : Q →* AddMonoid.End (Fix Z' Y) :=
    { toFun := fun g =>
        { toFun := fun y => ⟨o (g : Γ) • y.1, fun b hb => by
            rw [oo, ← hc g g.2 b hb, ← oo, y.2 b hb]⟩
          map_zero' := Subtype.ext (smul_zero _)
          map_add' := fun x y => Subtype.ext (smul_add _ _ _) }
      map_one' := AddMonoidHom.ext fun y => Subtype.ext (o1 y.1)
      map_mul' := fun g k => AddMonoidHom.ext fun y => Subtype.ext (oo _ _ y.1).symm }
  obtain ⟨m, hm⟩ := exists_inv hl hZ' hY
  rw [(keyK hl hQ a (fun y => Subtype.ext (hY y)) fun v hv => ?_).2]
  · congr 1
    refine Nat.card_congr
      { toFun := fun y => ⟨y.1.1, fun g hg => ?_⟩
        invFun := fun y => ⟨⟨y.1, fun g hg => y.2 g (hZ ▸ Subgroup.mem_sup_right hg)⟩,
          fun g => Subtype.ext (y.2 g (hZ ▸ Subgroup.mem_sup_left g.2))⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let St : Subgroup Γ :=
      { carrier := {g | o g • y.1.1 = y.1.1}
        mul_mem' := fun {a b} ha hb => by
          show o (a * b) • _ = _
          rw [← oo, hb, ha]
        one_mem' := o1 _
        inv_mem' := fun {a} ha => by
          show o a⁻¹ • _ = _
          conv_lhs => rw [← ha, oo, inv_mul_cancel, o1] }
    have : Q ⊔ Z' ≤ St := sup_le (fun g hg => congrArg Subtype.val (y.2 ⟨g, hg⟩)) y.1.2
    exact this (hZ ▸ hg)
  · obtain ⟨b, hb⟩ := (higmanCriterion_of_satisfiesHigman h Q).h0 v.1 fun g hg => congrArg Subtype.val (hv ⟨g, hg⟩)
    refine ⟨m • ⟨GroupRingNormElement₂ Z' • b, fun g hg => of_smul_normElement_smul₂ hg b⟩, Subtype.ext ?_⟩
    rw [AddSubgroup.val_finsetSum]
    show _ = ∑ g : Q, o (g : Γ) • m • GroupRingNormElement₂ Z' • b
    rw [← nm_smul, sn, ← hm v.1, ← normElement_smul_of_fixed₂ v.2, hb]
    congr 1
    simp only [nm_smul, Finset.smul_sum, oo]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun q _ => by rw [hc _ q.2 _ z.2]

theorem fix_cyc (hl : l.Prime) [Finite Y] (hY : ∀ y : Y, l • y = 0) (h : SatisfiesHigmanCriterion Γ Y)
    (hY' : ∀ y : Y', l • y = 0) (h' : SatisfiesHigmanCriterion Γ Y')
    (e : ∀ g : Γ, ¬ l ∣ orderOf g →
      Nat.card (Fix (Subgroup.zpowers g) Y) = Nat.card (Fix (Subgroup.zpowers g) Y')) (z : Γ) :
    Nat.card (Fix (Subgroup.zpowers z) Y) = Nat.card (Fix (Subgroup.zpowers z) Y') := by
  haveI := Fact.mk hl
  obtain ⟨a, m, hm, hz⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos z).ne' l hl.one_lt.ne'
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero l)
  have o1 : orderOf (z ^ m) = l ^ a := by
    rw [orderOf_pow_of_dvd hm0 (hz ▸ dvd_mul_left _ _), hz,
      Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hm0)]
  have o2 : orderOf (z ^ l ^ a) = m := by
    rw [orderOf_pow_of_dvd (pow_ne_zero _ hl.ne_zero) (hz ▸ dvd_mul_right _ _), hz,
      Nat.mul_div_cancel_left _ (pow_pos hl.pos _)]
  have hQ : IsPGroup l (Subgroup.zpowers (z ^ m)) := IsPGroup.of_card (by rw [Nat.card_zpowers, o1])
  have hZ' : ¬ l ∣ Nat.card (Subgroup.zpowers (z ^ l ^ a)) := by rwa [Nat.card_zpowers, o2]
  have hc : ∀ x ∈ Subgroup.zpowers (z ^ m), ∀ y ∈ Subgroup.zpowers (z ^ l ^ a), x * y = y * x := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact (((Commute.refl z).pow_pow _ _).zpow_zpow _ _).eq
  have hZ : Subgroup.zpowers z = Subgroup.zpowers (z ^ m) ⊔ Subgroup.zpowers (z ^ l ^ a) := by
    refine le_antisymm (Subgroup.zpowers_le.2 ?_) (sup_le
      (Subgroup.zpowers_le.2 (Subgroup.npow_mem_zpowers _ _))
      (Subgroup.zpowers_le.2 (Subgroup.npow_mem_zpowers _ _)))
    obtain ⟨i, j, hij⟩ := Nat.isCoprime_iff_coprime.2
      (((Nat.Prime.coprime_iff_not_dvd hl).2 hm).symm.pow_right a)
    have : z = (z ^ m) ^ i * (z ^ l ^ a) ^ j := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm _ i,
        mul_comm _ j, hij, zpow_one]
    have h2 := Subgroup.mul_mem_sup (Subgroup.zpow_mem_zpowers (z ^ m) i)
      (Subgroup.zpow_mem_zpowers (z ^ l ^ a) j)
    rwa [← this] at h2
  have := e (z ^ l ^ a) (by rwa [o2])
  rw [fix_pow hl hY h _ _ _ hQ hZ' hc hZ, fix_pow hl hY' h' _ _ _ hQ hZ' hc hZ] at this
  exact Nat.pow_left_injective Nat.card_pos.ne' this

theorem fix_top (hl : l.Prime) [Finite Y] [Finite Y'] (hY : ∀ y : Y, l • y = 0) (h : SatisfiesHigmanCriterion Γ Y)
    (hY' : ∀ y : Y', l • y = 0) (h' : SatisfiesHigmanCriterion Γ Y')
    (e : ∀ g : Γ, ¬ l ∣ orderOf g →
      Nat.card (Fix (Subgroup.zpowers g) Y) = Nat.card (Fix (Subgroup.zpowers g) Y')) :
    Nat.card (Fix (⊤ : Subgroup Γ) Y) = Nat.card (Fix (⊤ : Subgroup Γ) Y') := by
  obtain ⟨r, hr, -⟩ := (char_mod hl hY h 0).choose_spec ⊤
  obtain ⟨r', hr', -⟩ := (char_mod hl hY' h' 0).choose_spec ⊤
  let N := Nat.card (⊤ : Subgroup Γ)
  let k := N * r + N * r'
  obtain ⟨χ, hχ⟩ := char_mod hl hY h k
  obtain ⟨χ', hχ'⟩ := char_mod hl hY' h' k
  have inj := Nat.pow_right_injective hl.two_le
  have h0 := sum_zero (fun g => χ g - χ' g) fun z => by
    obtain ⟨s, hs, h1⟩ := hχ (Subgroup.zpowers z)
    obtain ⟨s', hs', h2⟩ := hχ' (Subgroup.zpowers z)
    have : s = s' := inj (by
      show l ^ s = l ^ s'
      rw [← hs, ← hs', fix_cyc hl hY h hY' h' e])
    rw [Finset.sum_sub_distrib, h1, h2, this, sub_self]
  obtain ⟨s, hs, h1⟩ := hχ ⊤
  obtain ⟨s', hs', h2⟩ := hχ' ⊤
  obtain rfl : r = s := inj (hr.symm.trans hs)
  obtain rfl : r' = s' := inj (hr'.symm.trans hs')
  rw [Finset.sum_sub_distrib, ← Subgroup.topEquiv.toEquiv.sum_comp χ,
    ← Subgroup.topEquiv.toEquiv.sum_comp χ', sub_eq_zero] at h0
  have h3 : ((N * r : ℕ) : ZMod (l ^ (k + 1))) = (N * r' : ℕ) := by
    push_cast
    exact h1.symm.trans (h0.trans h2)
  have hk : k < l ^ (k + 1) := (Nat.lt_succ_self k).trans (Nat.lt_pow_self hl.one_lt)
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
  rw [hr, hr', Nat.eq_of_mul_eq_mul_left Nat.card_pos h3]

def conj (Γ : Type) [Group Γ] (X M : Type) [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X] [AddCommGroup M]
    [Module (IntegralGroupRing₂ Γ) M] : Representation ℤ Γ (X →+ M) where
  toFun g := AddMonoidHom.toIntLinearMap
    { toFun := fun f => (DistribSMul.toAddMonoidHom M (o g)).comp
        (f.comp (DistribSMul.toAddMonoidHom X (o g⁻¹)))
      map_zero' := by ext; simp
      map_add' := fun _ _ => by ext; simp }
  map_one' := by ext f x; simp
  map_mul' g h := by ext f x; simp [oo]

omit [Fintype Γ] in
theorem conj_smul (g : Γ) (f : (conj Γ X M).asModule) (x : X) :
    (conj Γ X M).asModuleEquiv (o g • f) x = o g • (conj Γ X M).asModuleEquiv f (o g⁻¹ • x) := by
  rw [Representation.asModuleEquiv_map_smul, o, Representation.asAlgebraHom_of]; rfl

theorem satisfiesHigmanCriterion_conj (h : SatisfiesHigmanCriterion Γ X) : SatisfiesHigmanCriterion Γ (conj Γ X M).asModule := by
  obtain ⟨θ, hθ⟩ := h
  let E := (conj Γ X M).asModuleEquiv
  refine ⟨{ toFun := fun f => E.symm ((E f).comp θ)
            map_zero' := by simp
            map_add' := fun a b => by rw [map_add, AddMonoidHom.add_comp, map_add] }, fun f => ?_⟩
  refine E.injective (AddMonoidHom.ext fun x => ?_)
  rw [map_sum, AddMonoidHom.finsetSum_apply]
  conv_rhs => rw [← hθ x, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [conj_smul]
  show o g • E (o g⁻¹ • f) (θ (o g⁻¹ • x)) = _
  rw [conj_smul, oo, mul_inv_cancel, o1, inv_inv]

omit [Fintype Γ] in
theorem fix_conj (S : Subgroup Γ) :
    Nat.card (Fix S (conj Γ X M).asModule) = Nat.card (Eqv S X M) := by
  refine Nat.card_congr ((conj Γ X M).asModuleEquiv.toEquiv.subtypeEquiv fun f =>
    ⟨fun h g hg x => ?_, fun h g hg => (conj Γ X M).asModuleEquiv.injective
      (AddMonoidHom.ext fun x => ?_)⟩)
  · have := conj_smul g f (o g • x)
    rw [h g hg, oo, inv_mul_cancel, o1] at this
    exact this
  · rw [conj_smul]
    refine (h g hg _).symm.trans ?_
    rw [oo, mul_inv_cancel, o1]; rfl

theorem card_lin : Nat.card (X →ₗ[IntegralGroupRing₂ Γ] M) = Nat.card (Eqv (⊤ : Subgroup Γ) X M) :=
  Nat.card_congr
    { toFun := fun f => ⟨f.toAddMonoidHom, fun g _ x => f.map_smul _ x⟩
      invFun := fun f => toLin f.1 fun g => f.2 g trivial
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end TateCohomologyHigman
open TateCohomologyHigman

theorem cartan : T.Cartan := by
  intro l Γ _ _ X X' M _ _ _ _ _ _ _ _ _ hl _ _ hM hX hX' e
  haveI : Finite (conj Γ X M).asModule := (DFunLike.finite (X →+ M) :)
  haveI : Finite (conj Γ X' M).asModule := (DFunLike.finite (X' →+ M) :)
  rw [card_lin, card_lin, ← fix_conj, ← fix_conj]
  refine fix_top hl (fun f => ?_) (satisfiesHigmanCriterion_conj hX) (fun f => ?_) (satisfiesHigmanCriterion_conj hX') fun g hg => ?_
  · exact (conj Γ X M).asModuleEquiv.injective (AddMonoidHom.ext fun x => by
      rw [map_nsmul, map_zero]; exact hM _)
  · exact (conj Γ X' M).asModuleEquiv.injective (AddMonoidHom.ext fun x => by
      rw [map_nsmul, map_zero]; exact hM _)
  · rw [fix_conj, fix_conj, ← equivariantCount_eq_card, ← equivariantCount_eq_card, e g hg]

end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace ContinuousAuxiliaryCharacter
variable {l : ℕ} (E : Dat l)

def OrbitPlaces₂ : Finset (ClassFieldsTheory.Pl E.K) := Finset.univ.image fun x : E.T × E.Γ => x.2 • E.y x.1
abbrev OrbitPlaceSubtype : Type := {w // w ∈ OrbitPlaces₂ E}
theorem mem_orbitPlaces_iff {w : ClassFieldsTheory.Pl E.K} : w ∈ OrbitPlaces₂ E ↔ ∃ P, ∃ γ : E.Γ, γ • E.y P = w := by
  simp [OrbitPlaces₂]
theorem smul_mem_orbitPlaces (σ : E.Γ) {w : ClassFieldsTheory.Pl E.K} (h : w ∈ OrbitPlaces₂ E) : σ • w ∈ OrbitPlaces₂ E := by
  obtain ⟨P, γ, rfl⟩ := (mem_orbitPlaces_iff E).1 h
  exact (mem_orbitPlaces_iff E).2 ⟨P, σ * γ, mul_smul _ _ _⟩
instance : MulAction E.Γ (OrbitPlaceSubtype E) where
  smul σ w := ⟨σ • w.1, smul_mem_orbitPlaces E σ w.2⟩
  one_smul w := Subtype.ext (one_smul _ w.1)
  mul_smul σ τ w := Subtype.ext (mul_smul σ τ w.1)
theorem OrbitPlaceSubtype.smul_val (σ : E.Γ) (w : OrbitPlaceSubtype E) : (σ • w).1 = σ • w.1 := rfl

theorem placeOrder_action_unit (g : E.Γ) (w : ClassFieldsTheory.Pl E.K) (u : E.Kˣ) : ClassFieldsTheory.I.og w (E.aK g u) = ClassFieldsTheory.I.og (g⁻¹ • w) u := by
  have h1 := ClassFieldsTheory.I.valuation_eq_exp_neg_orderAtPlace w (E.aK g u)
  have h2 := ClassFieldsTheory.I.valuation_eq_exp_neg_orderAtPlace (g⁻¹ • w) u
  rw [E.val_smul, inv_inv] at h2
  have : ((E.aK g u : E.Kˣ) : E.K) = g.1 (u : E.K) := rfl
  rw [this, h2] at h1
  exact neg_injective (WithZero.exp_injective h1).symm

variable (O : Obj E)
theorem mem_sUnits_iff (a : GroupRingModuleOfAction E.aK) : a ∈ O.U.comap O.κ ↔ ∀ w, w ∉ OrbitPlaces₂ E → ClassFieldsTheory.I.og w a.val = 0 := by
  rw [Submodule.mem_comap, O.hU]
  refine forall_congr' fun w => ?_
  have : (∀ P (γ : E.Γ), γ • E.y P ≠ w) ↔ w ∉ OrbitPlaces₂ E := by
    rw [mem_orbitPlaces_iff]; push Not; rfl
  rw [this, O.hκ]
  rfl

def ψ : O.U.comap O.κ →ₗ[IntegralGroupRing₂ E.Γ] Fn (Γ := E.Γ) (OrbitPlaceSubtype E) :=
  mkLin (AddMonoidHom.mk' (fun a => GroupRingModuleOfRep.mk _ fun w => ClassFieldsTheory.I.og w.1 a.1.val)
    fun a b => GroupRingModuleOfRep.ext (funext fun w => ClassFieldsTheory.I.orderAtPlace_mul₂ w.1 a.1.val b.1.val)) fun g a =>
      GroupRingModuleOfRep.ext (funext fun w => by
        rw [Fn.smul]
        change ClassFieldsTheory.I.og w.1 (o g • a.1).val = ClassFieldsTheory.I.og (g⁻¹ • w.1) a.1.val
        rw [GroupRingModuleOfAction.val_smul, placeOrder_action_unit])

theorem ψ_val (a : O.U.comap O.κ) (w : OrbitPlaceSubtype E) : (ψ E O a).val w = ClassFieldsTheory.I.og w.1 a.1.val := rfl

theorem mem_ker (a : O.U.comap O.κ) : a ∈ LinearMap.ker (ψ E O) ↔ ∀ w, ClassFieldsTheory.I.og w a.1.val = 0 := by
  rw [LinearMap.mem_ker]
  refine ⟨fun h w => ?_, fun h => GroupRingModuleOfRep.ext (funext fun w => h w.1)⟩
  by_cases hw : w ∈ OrbitPlaces₂ E
  · exact congrFun (congrArg GroupRingModuleOfRep.val h) ⟨w, hw⟩
  · exact (mem_sUnits_iff E O a.1).1 a.2 w hw

def integerUnitsToSUnits₂ : Additive (𝓞 E.K)ˣ →ₗ[ℤ] O.U.comap O.κ := (AddMonoidHom.mk'
  (fun u => ⟨GroupRingModuleOfAction.mk _ (Units.map (algebraMap (𝓞 E.K) E.K).toMonoidHom u.toMul),
    (mem_sUnits_iff E O _).2 fun w _ => ClassFieldsTheory.I.val_O _ w⟩)
  fun u v => Subtype.ext (GroupRingModuleOfAction.ext (by simp [GroupRingModuleOfAction.val_add, GroupRingModuleOfAction.val_mk]))).toIntLinearMap

theorem integerUnitsInclusion_val₂ (u : Additive (𝓞 E.K)ˣ) :
    (integerUnitsToSUnits₂ E O u).1.val = Units.map (algebraMap (𝓞 E.K) E.K).toMonoidHom u.toMul := rfl

theorem integerUnitsInclusion_injective₂ : Function.Injective (integerUnitsToSUnits₂ E O) := fun u v e => by
  have := congrArg (fun x : O.U.comap O.κ => (x.1.val : E.K)) e
  exact ClassFieldsTheory.I.unitsToSUnits_injective (T := (∅ : Set (ClassFieldsTheory.Pl E.K))) (ClassFieldsTheory.I.sUnitVal_injective this)

theorem mem_ker_iff_exists_integerUnitsInclusion₂ (a : O.U.comap O.κ) : a ∈ LinearMap.ker (ψ E O) ↔ ∃ u, integerUnitsToSUnits₂ E O u = a := by
  rw [mem_ker]
  refine ⟨fun h => ?_, ?_⟩
  · let x : Additive ((∅ : Set (ClassFieldsTheory.Pl E.K)).unit E.K) :=
      Additive.ofMul ⟨a.1.val, ClassFieldsTheory.I.mem_unit.2 fun w _ => h w⟩
    have hx : x ∈ LinearMap.range (ClassFieldsTheory.I.iO (∅ : Set (ClassFieldsTheory.Pl E.K))) := by
      rw [ClassFieldsTheory.I.range_unitsToSUnits_eq_ker]; exact funext fun w => absurd w.2 (Set.notMem_empty _)
    obtain ⟨u, hu⟩ := hx
    exact ⟨u, Subtype.ext (GroupRingModuleOfAction.ext (Units.ext (congrArg ClassFieldsTheory.I.vv hu)))⟩
  · rintro ⟨u, rfl⟩ w
    exact ClassFieldsTheory.I.val_O _ w

theorem fgE : Module.Finite (IntegralGroupRing₂ E.Γ) (O.U.comap O.κ) := by
  have : Module.Finite ℤ (O.U.comap O.κ) := by
    rw [Module.finite_def]
    refine Submodule.fg_of_fg_map_of_fg_inf_ker ((ψ E O).restrictScalars ℤ) (IsNoetherian.noetherian _) ?_
    have : (⊤ : Submodule ℤ (O.U.comap O.κ)) ⊓ LinearMap.ker ((ψ E O).restrictScalars ℤ) =
        LinearMap.range (integerUnitsToSUnits₂ E O) := by
      ext a
      rw [top_inf_eq, LinearMap.mem_ker, LinearMap.restrictScalars_apply, ← LinearMap.mem_ker, mem_ker_iff_exists_integerUnitsInclusion₂]
      rfl
    rw [this, LinearMap.range_eq_map]
    exact (Module.Finite.fg_top).map _
  exact Module.Finite.of_restrictScalars_finite ℤ _ _

theorem quotFin : Finite (Fn (Γ := E.Γ) (OrbitPlaceSubtype E) ⧸ LinearMap.range (ψ E O)) := by
  obtain ⟨c, c0, hc⟩ := ClassFieldsTheory.I.exists_uniform_orderAtPlace_eq_ite (L := E.K)
  choose u hu using hc
  have hmem : ∀ w : OrbitPlaceSubtype E, (c : ℤ) • dl w ∈ LinearMap.range (ψ E O) := fun w =>
    ⟨⟨GroupRingModuleOfAction.mk _ (u w.1), (mem_sUnits_iff E O _).2 fun v hv => by
      rw [GroupRingModuleOfAction.val_mk, hu, if_neg]; rintro rfl; exact hv w.2⟩, GroupRingModuleOfRep.ext (funext fun v => by
        rw [ψ_val, GroupRingModuleOfRep.val_zsmul, Pi.smul_apply, delta_val₃]
        change ClassFieldsTheory.I.og v.1 (u w.1) = _
        rw [hu]
        by_cases e : v = w
        · subst e; simp
        · rw [if_neg (fun h => e (Subtype.ext h)), if_neg e, smul_zero])⟩
  have hc : (0 : ℤ) < c := by exact_mod_cast Nat.pos_of_ne_zero c0
  refine Finite.of_surjective (fun r : OrbitPlaceSubtype E → Fin c =>
    (Submodule.Quotient.mk (∑ w, ((r w : ℕ) : ℤ) • dl w) :
      Fn (Γ := E.Γ) (OrbitPlaceSubtype E) ⧸ LinearMap.range (ψ E O))) fun x => ?_
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ x
  refine ⟨fun w => ⟨(f.val w % c).toNat, by
    have := Int.emod_nonneg (f.val w) hc.ne'
    have := Int.emod_lt_of_pos (f.val w) hc
    omega⟩, ?_⟩
  rw [Submodule.mkQ_apply, Submodule.Quotient.eq]
  have e : ∑ w, (((f.val w % c).toNat : ℕ) : ℤ) • dl w - ∑ w, f.val w • dl w =
      ∑ w, (-(f.val w / c)) • ((c : ℤ) • dl (Γ := E.Γ) w) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hc.ne'), smul_smul, ← sub_smul]
    congr 1
    rw [Int.emod_def]; ring
  rw [← fn_eq f] at e
  rw [e]
  exact Submodule.sum_mem _ fun w _ => zsmul_mem (hmem w) _

theorem euler_additive_sUnits_eq_ker_add_places {h : ModuleCat.{0} (IntegralGroupRing₂ E.Γ) → ℤ} (hh : Add h) :
    h (ModuleCat.of _ (O.U.comap O.κ)) = h (ModuleCat.of _ (LinearMap.ker (ψ E O))) +
      h (ModuleCat.of _ (Fn (Γ := E.Γ) (OrbitPlaceSubtype E))) := by
  have := fgE E O
  have h1 := hh.1 (ModuleCat.of _ (LinearMap.ker (ψ E O))) (ModuleCat.of _ (O.U.comap O.κ))
    (ModuleCat.of _ (LinearMap.range (ψ E O))) (LinearMap.ker (ψ E O)).subtype (ψ E O).rangeRestrict
    this Subtype.val_injective (fun y =>
      ⟨fun e => ⟨⟨y, LinearMap.mem_ker.2 (congrArg Subtype.val e)⟩, rfl⟩,
        by rintro ⟨⟨z, hz⟩, rfl⟩; exact Subtype.ext (LinearMap.mem_ker.1 hz)⟩) (ψ E O).surjective_rangeRestrict
  have h2 := add_inj hh (LinearMap.range (ψ E O)).subtype Subtype.val_injective (by
    rw [Submodule.range_subtype]; exact quotFin E O)
  exact h1.trans (congrArg _ h2.symm)

end ContinuousAuxiliaryCharacter
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped NumberField Classical
open NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace ContinuousAuxiliaryCharacter

theorem lat {M W : Type} [AddCommGroup M] [Module.Finite ℤ M] [Fintype W] (l : M →ₗ[ℤ] W → ℝ)
    (y : W → M) (h0 : ∀ x, ∑ w, l x w = 0) (hneg : ∀ w w', w' ≠ w → l (y w) w' < 0)
    (hr : Module.finrank ℤ M + 1 = Fintype.card W) :
    Function.Injective (Fintype.linearCombination ℤ fun w => ((y w, 1) : M × (Unit → ℤ))) ∧
      Finite ((M × (Unit → ℤ)) ⧸ LinearMap.range
        (Fintype.linearCombination ℤ fun w => ((y w, 1) : M × (Unit → ℤ)))) := by
  set φ : (W → ℤ) →ₗ[ℤ] M × (Unit → ℤ) := Fintype.linearCombination ℤ fun w => (y w, 1) with hφd
  obtain ⟨ε, e0, he⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ w w', w' ≠ w → l (y w) w' + ε < 0 := by
    have : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ w w', w' ≠ w → l (y w) w' + ε < 0 := by
      simp only [Filter.eventually_all]
      intro w w' h
      refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      filter_upwards [Iio_mem_nhds (neg_pos.2 (hneg w w' h))] with ε hε
      linarith [Set.mem_Iio.1 hε]
    obtain ⟨ε, a, b⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨ε, b, a⟩
  have hφ : Function.Injective φ := by
    refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
    have c1 : ∑ w, c w • y w = 0 := by
      simpa [φ, Fintype.linearCombination_apply, Prod.fst_sum] using congrArg Prod.fst hc
    have c2 : ∑ w, c w = 0 := by
      simpa [φ, Fintype.linearCombination_apply, Prod.snd_sum] using congrFun (congrArg Prod.snd hc) ()
    let A : Matrix W W ℝ := Matrix.of fun w' w => l (y w) w' + ε
    have hA : A.det ≠ 0 := Matrix.det_ne_zero_of_sum_col_pos (fun i j h => he j i h) fun j => by
      simp only [A, Matrix.of_apply, Finset.sum_add_distrib, h0, zero_add]
      exact Finset.sum_pos (fun _ _ => e0) ⟨j, Finset.mem_univ _⟩
    have : A.mulVec (fun w => (c w : ℝ)) = 0 := funext fun w' => by
      have d1 := congrFun (congrArg l c1) w'
      have d2 := congrArg (Int.cast : ℤ → ℝ) c2
      simp only [map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply] at d1
      simp only [zsmul_eq_mul, map_zero, Pi.zero_apply] at d1
      push_cast at d2
      simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, add_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, d2, mul_zero, add_zero, Pi.zero_apply]
      simpa only [mul_comm] using d1
    funext w
    simpa using congrFun (Matrix.eq_zero_of_mulVec_eq_zero hA this) w
  refine ⟨hφ, ?_⟩
  refine Module.finite_of_fg_torsion _ (Module.finrank_eq_zero_iff_isTorsion.1 ?_)
  have a := (LinearMap.range φ).finrank_quotient_add_finrank
  have b := (LinearMap.range (LinearMap.inl ℤ M (Unit → ℤ))).finrank_quotient_add_finrank
  rw [LinearMap.finrank_range_of_inj hφ, Module.finrank_fintype_fun_eq_card] at a
  rw [LinearMap.finrank_range_of_inj LinearMap.inl_injective, LinearMap.range_inl,
    (LinearMap.quotKerEquivOfSurjective _ LinearMap.snd_surjective).finrank_eq,
    Module.finrank_fintype_fun_eq_card, Fintype.card_unit] at b
  omega

end ContinuousAuxiliaryCharacter
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace ContinuousAuxiliaryCharacter
variable {l : ℕ} (E : Dat l)

@[instance_reducible]
def iAct : MulAction E.Γ (InfinitePlace E.K) where
  smul σ w := w.comap (σ⁻¹).1.toRingHom
  one_smul w := InfinitePlace.ext _ _ fun x => rfl
  mul_smul σ τ w := InfinitePlace.ext _ _ fun x => by
    show w (((σ * τ)⁻¹).1 x) = w ((τ⁻¹).1 ((σ⁻¹).1 x))
    rw [mul_inv_rev]; rfl
attribute [local instance] iAct
theorem iAct_apply (σ : E.Γ) (w : InfinitePlace E.K) (x : E.K) : (σ • w) x = w ((σ⁻¹).1 x) := rfl

def aO (σ : E.Γ) : (𝓞 E.K)ˣ →* (𝓞 E.K)ˣ := Units.map (RingOfIntegers.mapRingHom σ.1.toRingHom).toMonoidHom
theorem integerUnitAction_val (σ : E.Γ) (u : (𝓞 E.K)ˣ) : (((aO E σ u : (𝓞 E.K)ˣ) : 𝓞 E.K) : E.K) = σ.1 ((u : 𝓞 E.K) : E.K) :=
  rfl
theorem integerUnitAction_mul (σ τ : E.Γ) (u : (𝓞 E.K)ˣ) : aO E (σ * τ) u = aO E σ (aO E τ u) :=
  Units.ext (RingOfIntegers.ext rfl)

theorem ex_u' (w : InfinitePlace E.K) : ∃ u : (𝓞 E.K)ˣ, ∀ w', w' ≠ w → Real.log (w' ((u : 𝓞 E.K) : E.K)) < 0 :=
  Units.dirichletUnitTheorem.exists_unit E.K w
def u' (w : InfinitePlace E.K) : (𝓞 E.K)ˣ := (ex_u' E w).choose
def uu (w : InfinitePlace E.K) : (𝓞 E.K)ˣ := ∏ σ : E.Γ, aO E σ (u' E (σ⁻¹ • w))

theorem integerUnitAction_placeUnit (τ : E.Γ) (w : InfinitePlace E.K) : aO E τ (uu E w) = uu E (τ • w) := by
  simp only [uu, map_prod, ← integerUnitAction_mul]
  exact Fintype.prod_equiv (Equiv.mulLeft τ) _ _ fun σ => by
    simp [mul_inv_rev, mul_smul]

theorem log_placeUnit_neg_of_ne (w w' : InfinitePlace E.K) (h : w' ≠ w) : Real.log (w' ((uu E w : 𝓞 E.K) : E.K)) < 0 := by
  have e : ((uu E w : 𝓞 E.K) : E.K) = ∏ σ : E.Γ, σ.1 ((u' E (σ⁻¹ • w) : 𝓞 E.K) : E.K) := by
    simp only [uu, Units.coe_prod, map_prod, integerUnitAction_val]
  rw [e, map_prod, Real.log_prod]
  · refine Finset.sum_neg (fun σ _ => ?_) Finset.univ_nonempty
    have := (ex_u' E (σ⁻¹ • w)).choose_spec (σ⁻¹ • w') fun e => h (by simpa using congrArg (σ • ·) e)
    rwa [iAct_apply, inv_inv] at this
  · intro σ _
    refine (InfinitePlace.pos_iff.2 ?_).ne'
    simp

def aOh : E.Γ →* MulAut (𝓞 E.K)ˣ where
  toFun σ := { toFun := aO E σ, invFun := aO E σ⁻¹
               left_inv := fun u => by rw [← integerUnitAction_mul, inv_mul_cancel]; exact Units.ext (RingOfIntegers.ext rfl)
               right_inv := fun u => by rw [← integerUnitAction_mul, mul_inv_cancel]; exact Units.ext (RingOfIntegers.ext rfl)
               map_mul' := map_mul _ }
  map_one' := MulEquiv.ext fun u => Units.ext (RingOfIntegers.ext rfl)
  map_mul' σ τ := MulEquiv.ext fun u => integerUnitAction_mul E σ τ u
abbrev IntegerUnitsModule : Type := GroupRingModuleOfAction (aOh E)
instance : Module.Finite ℤ (IntegerUnitsModule E) := inferInstanceAs (Module.Finite ℤ (Additive (𝓞 E.K)ˣ))
instance : Module.Finite (IntegralGroupRing₂ E.Γ) (IntegerUnitsModule E) := Module.Finite.of_restrictScalars_finite ℤ _ _

abbrev T0 : Type := IntegerUnitsModule E × PermutationModule₂ (⊤ : Subgroup E.Γ)
def vv (w : InfinitePlace E.K) : T0 E := (GroupRingModuleOfAction.mk _ (uu E w), Submodule.Quotient.mk 1)

theorem smul_placeUnitVector (g : E.Γ) (w : InfinitePlace E.K) : o g • vv E w = vv E (g • w) := by
  refine Prod.ext ?_ ?_
  · change o g • GroupRingModuleOfAction.mk _ (uu E w) = GroupRingModuleOfAction.mk _ (uu E (g • w))
    exact GroupRingModuleOfAction.ext (by rw [GroupRingModuleOfAction.val_smul, GroupRingModuleOfAction.val_mk, GroupRingModuleOfAction.val_mk, ← integerUnitAction_placeUnit]; rfl)
  · change o g • (Submodule.Quotient.mk 1 : PermutationModule₂ (⊤ : Subgroup E.Γ)) = Submodule.Quotient.mk 1
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, show (1 : IntegralGroupRing₂ E.Γ) = o 1 from (map_one o).symm]
    exact permutationModule_mk_eq_of_inv_mul_mem (Subgroup.mem_top _)

def Θ : Fn (Γ := E.Γ) (InfinitePlace E.K) →ₗ[IntegralGroupRing₂ E.Γ] T0 E :=
  mkLin (AddMonoidHom.mk' (fun f => ∑ w, f.val w • vv E w) fun a b => by
    simp only [GroupRingModuleOfRep.val_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]) fun g f => by
    change ∑ w, (o g • f).val w • vv E w = o g • ∑ w, f.val w • vv E w
    simp only [Fn.smul, Finset.smul_sum, smul_comm (o g) (f.val _), smul_placeUnitVector]
    exact (Fintype.sum_equiv (MulAction.toPerm g) _ _ fun w => by simp).symm

variable (O : Obj E)
def kO : IntegerUnitsModule E →ₗ[IntegralGroupRing₂ E.Γ] O.U.comap O.κ :=
  mkLin (AddMonoidHom.mk' (fun x : IntegerUnitsModule E => integerUnitsToSUnits₂ E O (Additive.ofMul x.val)) fun a b => by
    rw [GroupRingModuleOfAction.val_add, ofMul_mul, map_add]) fun g x => by
    change integerUnitsToSUnits₂ E O (Additive.ofMul (o g • x).val) = o g • integerUnitsToSUnits₂ E O (Additive.ofMul x.val)
    refine Subtype.ext (GroupRingModuleOfAction.ext (Units.ext ?_))
    simp only [Submodule.coe_smul, GroupRingModuleOfAction.val_smul, integerUnitsInclusion_val₂]
    rfl

theorem integerUnitsModuleMap_injective : Function.Injective (kO E O) := fun a b e =>
  GroupRingModuleOfAction.ext (Additive.ofMul.injective (integerUnitsInclusion_injective₂ E O e))

theorem mem_ker_iff_exists_integerUnitsModuleMap (a : O.U.comap O.κ) : a ∈ LinearMap.ker (ψ E O) ↔ ∃ x, kO E O x = a := by
  rw [mem_ker_iff_exists_integerUnitsInclusion₂]
  exact ⟨fun ⟨u, hu⟩ => ⟨GroupRingModuleOfAction.mk _ u.toMul, hu⟩, fun ⟨x, hx⟩ => ⟨_, hx⟩⟩

theorem euler_additive_sUnits_eq_integerUnits_add_places {h : ModuleCat.{0} (IntegralGroupRing₂ E.Γ) → ℤ} (hh : Add h) :
    h (ModuleCat.of _ (O.U.comap O.κ)) = h (ModuleCat.of _ (IntegerUnitsModule E)) +
      h (ModuleCat.of _ (Fn (Γ := E.Γ) (OrbitPlaceSubtype E))) := by
  have := fgE E O
  have h1 := hh.1 (ModuleCat.of _ (IntegerUnitsModule E)) (ModuleCat.of _ (O.U.comap O.κ))
    (ModuleCat.of _ (LinearMap.range (ψ E O))) (kO E O) (ψ E O).rangeRestrict
    this (integerUnitsModuleMap_injective E O) (fun y =>
      ⟨fun e => (mem_ker_iff_exists_integerUnitsModuleMap E O y).1 (LinearMap.mem_ker.2 (congrArg Subtype.val e)),
        fun hy => Subtype.ext (LinearMap.mem_ker.1 ((mem_ker_iff_exists_integerUnitsModuleMap E O y).2 hy))⟩) (ψ E O).surjective_rangeRestrict
  have h2 := add_inj hh (LinearMap.range (ψ E O)).subtype Subtype.val_injective (by
    rw [Submodule.range_subtype]; exact quotFin E O)
  exact h1.trans (congrArg _ h2.symm)

end ContinuousAuxiliaryCharacter
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace ContinuousAuxiliaryCharacter
attribute [local instance] iAct
variable {l : ℕ} (E : Dat l)

def lK : Additive (𝓞 E.K)ˣ →ₗ[ℤ] InfinitePlace E.K → ℝ := (AddMonoidHom.mk'
  (fun x w => w.mult * Real.log (w (x.toMul : E.K))) fun a b => funext fun w => by
    simp [Real.log_mul (Units.pos_at_place _ _).ne' (Units.pos_at_place _ _).ne', mul_add]).toIntLinearMap

def φK : (InfinitePlace E.K → ℤ) →ₗ[ℤ] Additive (𝓞 E.K)ˣ × (Unit → ℤ) :=
  Fintype.linearCombination ℤ fun w => (Additive.ofMul (uu E w), 1)

theorem unitLatticeMap_injective_and_finite_coker : Function.Injective (φK E) ∧
    Finite ((Additive (𝓞 E.K)ˣ × (Unit → ℤ)) ⧸ LinearMap.range (φK E)) := lat (lK E) (fun w => Additive.ofMul (uu E w)) (fun x => Units.sum_mult_mul_log x.toMul)
  (fun w w' h => mul_neg_of_pos_of_neg (Nat.cast_pos.2 InfinitePlace.mult_pos) (log_placeUnit_neg_of_ne E w w' h))
  (by rw [Units.finrank_eq, Units.rank, Nat.sub_add_cancel Fintype.card_pos])

def J : Additive (𝓞 E.K)ˣ × (Unit → ℤ) →+ T0 E :=
  AddMonoidHom.prodMap (AddMonoidHom.mk' (fun m => GroupRingModuleOfAction.mk (aOh E) m.toMul) fun _ _ => rfl)
    (AddMonoidHom.mk' (fun n => n () • Submodule.Quotient.mk 1) fun _ _ => add_smul _ _ _)

theorem J_inj : Function.Injective (J E) := by
  intro x y hxy
  have h1 : (J E x).1 = (J E y).1 := congrArg Prod.fst hxy
  have h2 : (J E x).2 = (J E y).2 := congrArg Prod.snd hxy
  exact Prod.ext (Additive.toMul.injective h1) (funext fun u => (top_bij (Γ := E.Γ)).1 h2)

theorem J_surj : Function.Surjective (J E) := fun t => by
  obtain ⟨n, hn⟩ := (top_bij (Γ := E.Γ)).2 t.2
  exact ⟨(Additive.ofMul t.1.val, fun _ => n), Prod.ext rfl hn⟩

theorem Θ_eq (f : Fn (Γ := E.Γ) (InfinitePlace E.K)) :
    Θ E f = J E (φK E f.val) := by
  have e : φK E f.val = ∑ w, f.val w • ((Additive.ofMul (uu E w), 1) : Additive (𝓞 E.K)ˣ × (Unit → ℤ)) :=
    Fintype.linearCombination_apply _ _ _
  rw [e, map_sum]
  show ∑ w, f.val w • vv E w = _
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_zsmul]
  congr 1
  exact Prod.ext rfl (by simp [J, vv])

theorem Θ_inj : Function.Injective (Θ E) := by
  intro a b e
  rw [Θ_eq, Θ_eq] at e
  exact GroupRingModuleOfRep.ext ((unitLatticeMap_injective_and_finite_coker E).1 ((J_inj E) e))

theorem Θ_fin : Finite (T0 E ⧸ LinearMap.range (Θ E)) := by
  have hQ := (unitLatticeMap_injective_and_finite_coker E).2
  let rep : (Additive (𝓞 E.K)ˣ × (Unit → ℤ)) ⧸ LinearMap.range (φK E) → Additive (𝓞 E.K)ˣ × (Unit → ℤ) :=
    fun q => (Submodule.Quotient.mk_surjective _ q).choose
  refine Finite.of_surjective (fun q => (Submodule.Quotient.mk (J E (rep q)) :
    T0 E ⧸ LinearMap.range (Θ E))) fun x => ?_
  obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨z, rfl⟩ := J_surj E t
  refine ⟨Submodule.Quotient.mk z, ?_⟩
  have hz := (Submodule.Quotient.mk_surjective (LinearMap.range (φK E)) (Submodule.Quotient.mk z)).choose_spec
  obtain ⟨c, hc⟩ := (Submodule.Quotient.eq _).1 hz
  show Submodule.Quotient.mk (J E (rep _)) = _
  rw [Submodule.Quotient.eq]
  refine ⟨GroupRingModuleOfRep.mk _ c, ?_⟩
  rw [Θ_eq, GroupRingModuleOfRep.val_mk, hc, map_sub]

theorem euler_additive_infinitePlaces_eq_units_add_int {h : ModuleCat.{0} (IntegralGroupRing₂ E.Γ) → ℤ} (hh : Add h) :
    h (ModuleCat.of _ (Fn (Γ := E.Γ) (InfinitePlace E.K))) =
      h (ModuleCat.of _ (IntegerUnitsModule E)) + h (ModuleCat.of _ (PermutationModule₂ (⊤ : Subgroup E.Γ))) :=
  (add_inj hh (Θ E) (Θ_inj E) (Θ_fin E)).symm.trans (add_prod hh)

end ContinuousAuxiliaryCharacter
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped NumberField Classical ComplexConjugate
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace ContinuousAuxiliaryCharacter
attribute [local instance] iAct
variable {l : ℕ} (E : Dat l)

def φj (j : InfinitePlace E.F) : Qb →+* ℂ := (E.hc j).choose
theorem φj_F (j : InfinitePlace E.F) : InfinitePlace.mk ((φj E j).comp (algebraMap E.F Qb)) = j :=
  (E.hc j).choose_spec.1
theorem φj_c (j : InfinitePlace E.F) (z : Qb) : φj E j ((E.c j : G) z) = conj (φj E j z) :=
  (E.hc j).choose_spec.2 z
def wj (j : InfinitePlace E.F) : InfinitePlace E.K := InfinitePlace.mk ((φj E j).comp (algebraMap E.K Qb))

theorem smul_infinitePlaceAbove_apply₂ (g : Gal E.F) (j : InfinitePlace E.F) (x : E.K) :
    (E.p g • wj E j) x = ‖φj E j (((g : G)⁻¹ : G) (x : Qb))‖ := by
  rw [iAct_apply, ← map_inv]
  show ‖φj E j (((E.p g⁻¹).1 x : E.K) : Qb)‖ = _
  rw [E.p_val]; rfl

theorem ex_aut (φ Φ : Qb →+* ℂ) : ∃ g : G, ∀ z, φ (g z) = Φ z := by
  let _ : Algebra Qb ℂ := φ.toAlgebra
  have : IsScalarTower ℚ Qb ℂ := IsScalarTower.of_algebraMap_eq fun x => by simp
  let ψ : Qb →ₐ[ℚ] ℂ := Φ.toRatAlgHom
  exact ⟨ψ.restrictNormal' Qb, fun x => ψ.restrictNormal_commutes Qb x⟩

theorem eq_of_smul_infinitePlaceAbove_eq₂ (i i' : InfinitePlace E.F) (γ : E.Γ) (h : γ • wj E i = wj E i') : i = i' := by
  obtain ⟨g, rfl⟩ := E.p_surj γ
  rw [← φj_F E i, ← φj_F E i']
  refine InfinitePlace.ext _ _ fun x => ?_
  have := congrArg (fun w : InfinitePlace E.K => w ⟨x, E.gal.1 x.2⟩) h
  simp only [smul_infinitePlaceAbove_apply₂] at this
  rw [show ((g : G)⁻¹ : G) (x : Qb) = x from mem_Gal.1 (inv_mem g.2) x x.2] at this
  exact this

theorem stabilizer_infinitePlaceAbove₂ (j : InfinitePlace E.F) :
    MulAction.stabilizer E.Γ (wj E j) = Subgroup.zpowers (E.p (E.c j)) := by
  have c2 : (E.c j : G) * E.c j = 1 := WeilDeligneTheory.F.conj_sq (E.hc j)
  have ci : ((E.c j : G)⁻¹ : G) = E.c j := inv_eq_of_mul_eq_one_right c2
  refine le_antisymm ?_ (Subgroup.zpowers_le.2 ?_)
  · intro σ hσ
    obtain ⟨g, rfl⟩ := E.p_surj σ
    have h : InfinitePlace.mk (((φj E j).comp (algebraMap E.K Qb)).comp ((E.p g)⁻¹).1.toRingHom) =
        InfinitePlace.mk ((φj E j).comp (algebraMap E.K Qb)) := hσ
    rcases InfinitePlace.mk_eq_iff.1 h with e | e
    · have : (E.p g)⁻¹ = 1 := Subtype.ext (RingEquiv.ext fun x =>
        ((φj E j).comp (algebraMap E.K Qb)).injective (RingHom.congr_fun e x))
      rw [inv_eq_one.1 this]; exact one_mem _
    · have : (E.p g)⁻¹ = E.p (E.c j) := Subtype.ext (RingEquiv.ext fun x => by
        refine ((φj E j).comp (algebraMap E.K Qb)).injective ?_
        have e1 := RingHom.congr_fun e x
        rw [NumberField.ComplexEmbedding.conjugate_coe_eq] at e1
        rw [RingHom.comp_apply, RingHom.comp_apply]
        change φj E j (((E.p g)⁻¹).1 x : Qb) = φj E j (((E.p (E.c j)).1 x : E.K) : Qb)
        rw [E.p_val, φj_c]
        have e2 := congrArg conj e1
        rw [RCLike.conj_conj] at e2
        exact e2)
      rw [← inv_inv (E.p g), this]
      exact inv_mem (Subgroup.mem_zpowers _)
  · refine InfinitePlace.ext _ _ fun x => ?_
    rw [smul_infinitePlaceAbove_apply₂, ci, φj_c, Complex.norm_conj]
    exact (InfinitePlace.apply ((φj E j).comp (algebraMap E.K Qb)) x).symm

theorem exists_smul_infinitePlaceAbove_eq₂ (w : InfinitePlace E.K) : ∃ j, ∃ σ : E.Γ, σ • wj E j = w := by
  let incl : E.F →+* E.K := (IntermediateField.inclusion E.gal.1).toRingHom
  obtain ⟨Φ, hΦ⟩ := CharactersWithLocalConditions.exists_ext E.K w.embedding
  have hj : InfinitePlace.mk (Φ.comp (algebraMap E.F Qb)) = w.comap incl := by
    conv_rhs => rw [← InfinitePlace.mk_embedding w]
    rw [InfinitePlace.comap_mk]
    congr 1
    exact RingHom.ext fun x => hΦ (incl x)
  obtain ⟨Φ0, h0F, h0w⟩ : ∃ Φ0 : Qb →+* ℂ, (∀ x : E.F, Φ0 x = φj E (w.comap incl) x) ∧
      ∀ x : E.K, ‖Φ0 x‖ = w x := by
    rcases InfinitePlace.mk_eq_iff.1 (hj.trans (φj_F E _).symm) with e | e
    · exact ⟨Φ, fun x => RingHom.congr_fun e x, fun x => by
        rw [hΦ]; exact InfinitePlace.norm_embedding_eq w x⟩
    · exact ⟨(starRingEnd ℂ).comp Φ, fun x => RingHom.congr_fun e x, fun x => by
        rw [RingHom.comp_apply, Complex.norm_conj, hΦ]; exact InfinitePlace.norm_embedding_eq w x⟩
  obtain ⟨g, hg⟩ := ex_aut (φj E (w.comap incl)) Φ0
  have hgF : g ∈ Gal E.F := mem_Gal.2 fun x hx =>
    (φj E (w.comap incl)).injective ((hg x).trans (h0F ⟨x, hx⟩))
  refine ⟨w.comap incl, (E.p ⟨g, hgF⟩)⁻¹, InfinitePlace.ext _ _ fun x => ?_⟩
  rw [iAct_apply, inv_inv]
  show ‖φj E (w.comap incl) (((E.p ⟨g, hgF⟩).1 x : E.K) : Qb)‖ = w x
  rw [E.p_val]
  exact (congrArg norm (hg x)).trans (h0w x)

end ContinuousAuxiliaryCharacter
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace ContinuousAuxiliaryCharacter
attribute [local instance] iAct
variable {l : ℕ} (E : Dat l)

def yS (i : E.T) : OrbitPlaceSubtype E := ⟨E.y i, (mem_orbitPlaces_iff E).2 ⟨i, 1, one_smul _ _⟩⟩

theorem stabilizer_orbitPlace_eq (i : E.T) : MulAction.stabilizer E.Γ (yS E i) = MulAction.stabilizer E.Γ (E.y i) := by
  ext g
  simp only [MulAction.mem_stabilizer_iff]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

theorem euler_additive_finitePlaces_permutationModule {h : ModuleCat.{0} (IntegralGroupRing₂ E.Γ) → ℤ} (hh : Add h)
    (hy : ∀ i i' (γ : E.Γ), γ • E.y i = E.y i' → i = i') :
    h (ModuleCat.of _ (Fn (Γ := E.Γ) (OrbitPlaceSubtype E))) =
      ∑ i, h (ModuleCat.of _ (PermutationModule₂ (MulAction.stabilizer E.Γ (E.y i)))) := by
  have e := LinearEquiv.ofBijective (Ψ (Γ := E.Γ) (yS E))
    (Ψ_bij _ (fun i i' γ h => hy i i' γ (congrArg Subtype.val h)) fun u => by
      obtain ⟨i, γ, hu⟩ := (mem_orbitPlaces_iff E).1 u.2
      exact ⟨i, γ, Subtype.ext hu⟩)
  rw [← add_iso hh e, add_pi hh]
  exact Finset.sum_congr rfl fun i _ => by rw [stabilizer_orbitPlace_eq]

theorem euler_additive_infinitePlaces_permutationModule {h : ModuleCat.{0} (IntegralGroupRing₂ E.Γ) → ℤ} (hh : Add h) :
    h (ModuleCat.of _ (Fn (Γ := E.Γ) (InfinitePlace E.K))) =
      ∑ j, h (ModuleCat.of _ (PermutationModule₂ (Subgroup.zpowers (E.p (E.c j))))) := by
  have e := LinearEquiv.ofBijective (Ψ (Γ := E.Γ) (wj E)) (Ψ_bij _ (eq_of_smul_infinitePlaceAbove_eq₂ E) (exists_smul_infinitePlaceAbove_eq₂ E))
  rw [← add_iso hh e, add_pi hh]
  exact Finset.sum_congr rfl fun j _ => by rw [stabilizer_infinitePlaceAbove₂]

end ContinuousAuxiliaryCharacter

theorem module_finite_sUnits_groupRing {l : ℕ} (E : Dat l) (O : Obj E) : Module.Finite (IntegralGroupRing₂ E.Γ) (O.U.comap O.κ) := ContinuousAuxiliaryCharacter.fgE E O

theorem f_euler {l : ℕ} (E : Dat l) (O : Obj E)
    (hstab : ∀ i, MulAction.stabilizer E.Γ (E.y i) = (E.D i).map E.p)
    (hy : ∀ i i' (γ : E.Γ), γ • E.y i = E.y i' → i = i') :
    ∀ h, Add (Γ := E.Γ) h → h (ModuleCat.of _ (O.U.comap O.κ)) +
      h (ModuleCat.of _ (PermutationModule₂ (⊤ : Subgroup E.Γ))) =
      ∑ i, h (ModuleCat.of _ (PermutationModule₂ ((E.D i).map E.p))) +
        ∑ j, h (ModuleCat.of _ (PermutationModule₂ (Subgroup.zpowers (E.p (E.c j))))) := by
  intro h hh
  have a := ContinuousAuxiliaryCharacter.euler_additive_sUnits_eq_integerUnits_add_places E O hh
  have b := ContinuousAuxiliaryCharacter.euler_additive_infinitePlaces_eq_units_add_int E hh
  have c := ContinuousAuxiliaryCharacter.euler_additive_infinitePlaces_permutationModule E hh
  have d := ContinuousAuxiliaryCharacter.euler_additive_finitePlaces_permutationModule E hh hy
  have d' : ∑ i, h (ModuleCat.of _ (PermutationModule₂ (MulAction.stabilizer E.Γ (E.y i)))) =
      ∑ i, h (ModuleCat.of _ (PermutationModule₂ ((E.D i).map E.p))) := Finset.sum_congr rfl fun i _ => by rw [hstab]
  omega

example {l : ℕ} (E : Dat l) (O : Obj E) (hF : O.IsClassFieldData) : Module.Finite (IntegralGroupRing₂ E.Γ) (O.U.comap O.κ) := hF.fgE
example {l : ℕ} (E : Dat l) (O : Obj E) (hF : O.IsClassFieldData) :
    ∀ h, Add (Γ := E.Γ) h → h (ModuleCat.of _ (O.U.comap O.κ)) +
      h (ModuleCat.of _ (PermutationModule₂ (⊤ : Subgroup E.Γ))) =
      ∑ i, h (ModuleCat.of _ (PermutationModule₂ ((E.D i).map E.p))) +
        ∑ j, h (ModuleCat.of _ (PermutationModule₂ (Subgroup.zpowers (E.p (E.c j))))) := hF.euler
example {l : ℕ} (E : Dat l) (O : Obj E) (hF : O.IsClassFieldData) :
    ∀ i, MulAction.stabilizer E.Γ (E.y i) = (E.D i).map E.p := hF.stab
example {l : ℕ} (E : Dat l) (O : Obj E) (hF : O.IsClassFieldData) :
    ∀ i i' (γ : E.Γ), γ • E.y i = E.y i' → i = i' := hF.y_inj

end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace StabilizerModules
open AugmentationSequences
variable {l : ℕ} {Γ H : Type} [Group Γ] [Group H] [Fintype Γ] {p : H →* Γ} {X J Kx Y T R : Type}
  [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X] [AddCommGroup J] [Module (IntegralGroupRing₂ Γ) J] [AddCommGroup Kx] [Module (IntegralGroupRing₂ Γ) Kx]
  [MulAction Γ Y] [Fintype T] [Fintype R] {r : H → X} {Φ : J →ₗ[IntegralGroupRing₂ Γ] X} {κ : Kx →ₗ[IntegralGroupRing₂ Γ] J}
  {pr : Y → J →+ J} {U : Submodule (IntegralGroupRing₂ Γ) J} {D : T → Subgroup H} {y : T → Y} {ρ : T → H → J} {c : R → H}

def oH {A : Type} [AddCommGroup A] [Module (IntegralGroupRing₂ Γ) A] (g : Γ) : A →+ A := DistribSMul.toAddMonoidHom A (o g)
theorem groupElementAddHom_apply₂ {A : Type} [AddCommGroup A] [Module (IntegralGroupRing₂ Γ) A] (g : Γ) (a : A) : oH g a = o g • a := rfl

theorem p_stab (F : Form l p r Φ κ pr U D y ρ c) (i : T) (g : D i) : p g • y i = y i := by
  have : p g ∈ MulAction.stabilizer Γ (y i) := by
    rw [F.stab]; exact Subgroup.mem_map_of_mem p g.2
  exact this

theorem proj_smul_localReciprocity (F : Form l p r Φ κ pr U D y ρ c) (i : T) (γ : Γ) (n : D i) (h : p n = 1) :
    pr (γ • y i) (o γ • ρ i n) = o γ • ρ i n := by
  rw [← F.projectionSmul₂, (F.ρ_range i (ρ i n)).2 ⟨n, n.2, h, rfl⟩]

theorem exists_placeProjection₂ (F : Form l p r Φ κ pr U D y ρ c) (w : Y) : ∃ f : Sp p D ρ →+ Sp p D ρ,
    (∀ a, f (inJ p D ρ a) = inJ p D ρ (pr w a)) ∧
    ∀ (γ : Γ) i g, f (o γ • dd p D ρ i g) = if γ • y i = w then o γ • dd p D ρ i g else 0 := by
  refine Sp.exists_addMonoidHom_from_Sp (p := p) (D := D) (ρ := ρ) ((inJ p D ρ).toAddMonoidHom.comp (pr w))
    (fun (γ : Γ) i g => if γ • y i = w then o γ • dd p D ρ i g else 0) (fun γ i g h => ?_) (fun γ i n h => ?_)
  · have e : (γ * p g) • y i = γ • y i := by rw [mul_smul, p_stab F]
    simp only [e]
    split_ifs
    · rw [universalCocycle_mul, smul_add, o_smul_smul]
    · simp
  · have h3 := proj_smul_localReciprocity F i γ n h
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
    split_ifs with e
    · rw [← e, h3, dd_eq_inJ_of_mem_ker i n h, map_smul]
    · rw [← h3, F.projectionOrthogonal₂ w _ _ (Ne.symm e), map_zero]

def prS (F : Form l p r Φ κ pr U D y ρ c) (w : Y) : Sp p D ρ →+ Sp p D ρ := (exists_placeProjection₂ F w).choose
variable (F : Form l p r Φ κ pr U D y ρ c)
theorem splittingProj_inclusion (w : Y) (a : J) : prS F w (inJ p D ρ a) = inJ p D ρ (pr w a) := (exists_placeProjection₂ F w).choose_spec.1 a
theorem splittingProj_smul_localCocycle (w : Y) (γ : Γ) (i : T) (g : D i) :
    prS F w (o γ • dd p D ρ i g) = if γ • y i = w then o γ • dd p D ρ i g else 0 :=
  (exists_placeProjection₂ F w).choose_spec.2 γ i g

theorem smul_splittingProj (g : Γ) (w : Y) (z : Sp p D ρ) : o g • prS F w z = prS F (g • w) (o g • z) := by
  refine Sp.extA (f := (oH g).comp (prS F w)) (g := (prS F (g • w)).comp (oH g)) (fun a => ?_) (fun γ i s => ?_) z
  · simp only [AddMonoidHom.comp_apply, groupElementAddHom_apply₂, splittingProj_inclusion, ← map_smul]
    rw [F.projectionSmul₂]
  · simp only [AddMonoidHom.comp_apply, groupElementAddHom_apply₂, splittingProj_smul_localCocycle, o_smul_smul, mul_smul, smul_left_cancel_iff]
    split_ifs <;> simp_all [o_smul_smul]

theorem splittingProj_idempotent (w : Y) (z : Sp p D ρ) : prS F w (prS F w z) = prS F w z := by
  refine Sp.extA (f := (prS F w).comp (prS F w)) (g := prS F w) (fun a => ?_) (fun γ i s => ?_) z
  · simp only [AddMonoidHom.comp_apply, splittingProj_inclusion, F.pr_idem]
  · simp only [AddMonoidHom.comp_apply, splittingProj_smul_localCocycle]
    split_ifs
    · rw [splittingProj_smul_localCocycle, if_pos ‹_›]
    · simp

theorem splittingProj_orthogonal {w w' : Y} (h : w ≠ w') (z : Sp p D ρ) : prS F w (prS F w' z) = 0 := by
  refine Sp.extA (f := (prS F w).comp (prS F w')) (g := 0) (fun a => ?_) (fun γ i s => ?_) z
  · simp only [AddMonoidHom.comp_apply, splittingProj_inclusion, F.projectionOrthogonal₂ _ _ _ h, map_zero, AddMonoidHom.zero_apply]
  · simp only [AddMonoidHom.comp_apply, splittingProj_smul_localCocycle, AddMonoidHom.zero_apply]
    split_ifs with e
    · rw [splittingProj_smul_localCocycle, if_neg (by rw [e]; exact Ne.symm h)]
    · simp

def PlacesInOrbits (y : T → Y) : Finset Y := Finset.univ.image fun q : Γ × T => q.1 • y q.2
theorem mem_Wf {w : Y} : w ∈ PlacesInOrbits (Γ := Γ) y ↔ ∃ (γ : Γ) (i : T), γ • y i = w := by
  simp [PlacesInOrbits]
theorem smul_mem_Wf (γ : Γ) (i : T) : γ • y i ∈ PlacesInOrbits (Γ := Γ) y := mem_Wf.2 ⟨γ, i, rfl⟩

theorem ne_W {w w' : Y} (hw : w ∉ PlacesInOrbits (Γ := Γ) y) (hw' : w' ∈ PlacesInOrbits (Γ := Γ) y) : w' ≠ w := fun e => hw (e ▸ hw')

theorem sub_sum_splittingProj (z : Sp p D ρ) : z - ∑ w ∈ PlacesInOrbits (Γ := Γ) y, prS F w z ∈ LinearMap.range (inJ p D ρ) := by
  let V : AddSubgroup (Sp p D ρ) := (LinearMap.range (inJ p D ρ)).toAddSubgroup.comap
    (AddMonoidHom.id _ - ∑ w ∈ PlacesInOrbits (Γ := Γ) y, prS F w)
  have hV : ∀ z, z ∈ V ↔ z - ∑ w ∈ PlacesInOrbits (Γ := Γ) y, prS F w z ∈ LinearMap.range (inJ p D ρ) := fun z => by
    simp only [V, AddSubgroup.mem_comap, AddMonoidHom.sub_apply, AddMonoidHom.id_apply,
      AddMonoidHom.finsetSum_apply, Submodule.mem_toAddSubgroup]
  refine (hV z).1 (Sp.topA V (fun a => (hV _).2 ?_) (fun γ i g => (hV _).2 ?_) z)
  · simp only [splittingProj_inclusion, ← map_sum, ← map_sub]; exact ⟨_, rfl⟩
  · simp only [splittingProj_smul_localCocycle]
    rw [Finset.sum_ite_eq, if_pos (smul_mem_Wf γ i), sub_self]; exact Submodule.zero_mem _

theorem eq_zero_of_splittingProj_eq_zero (z : Sp p D ρ) (h : ∀ w, prS F w z = 0) : z = 0 := by
  obtain ⟨a, ha⟩ := sub_sum_splittingProj F z
  simp only [h, Finset.sum_const_zero, sub_zero] at ha
  subst ha
  have : a = 0 := F.sep a fun w => inJ_injective F (by rw [← splittingProj_inclusion F, h, map_zero])
  rw [this, map_zero]

theorem splittingProj_mem_of_mem_placesInOrbits {w : Y} (hw : w ∈ PlacesInOrbits (Γ := Γ) y) (z : Sp p D ρ) : prS F w z ∈ SpU p D ρ U := by
  obtain ⟨γ, i, rfl⟩ := mem_Wf.1 hw
  let V : AddSubgroup (Sp p D ρ) := (SpU p D ρ U).toAddSubgroup.comap (prS F (γ • y i))
  refine Sp.topA V (fun a => ?_) (fun γ' i' g => ?_) z
  · change prS F _ _ ∈ SpU p D ρ U
    rw [splittingProj_inclusion, inJ_mem_SpU_iff F]; exact F.full i γ a
  · change prS F _ _ ∈ SpU p D ρ U
    rw [splittingProj_smul_localCocycle]
    split_ifs
    · exact Submodule.smul_mem _ _ (dd_mem_SpU _ _)
    · exact Submodule.zero_mem _

theorem splittingProj_mem_unitSubmodule (w : Y) {z : Sp p D ρ} (hz : z ∈ SpU p D ρ U) : prS F w z ∈ SpU p D ρ U := by
  by_cases hw : w ∈ PlacesInOrbits (Γ := Γ) y
  · exact splittingProj_mem_of_mem_placesInOrbits F hw z
  obtain ⟨a, ha⟩ := sub_sum_splittingProj F z
  have hs : ∑ w ∈ PlacesInOrbits (Γ := Γ) y, prS F w z ∈ SpU p D ρ U :=
    Submodule.sum_mem _ fun w hw => splittingProj_mem_of_mem_placesInOrbits F hw z
  have ha' : a ∈ U := (inJ_mem_SpU_iff F a).1 (by rw [ha]; exact Submodule.sub_mem _ hz hs)
  have e : prS F w z = inJ p D ρ (pr w a) := by
    rw [← splittingProj_inclusion F, ha, map_sub, map_sum, Finset.sum_eq_zero, sub_zero]
    exact fun w' hw' => splittingProj_orthogonal F (ne_W hw hw').symm z
  rw [e, inJ_mem_SpU_iff F]; exact F.projection_on_subgroup w a ha'

theorem off_W {w : Y} (hw : w ∉ PlacesInOrbits (Γ := Γ) y) {z : Sp p D ρ} (hz : z ∈ SpU p D ρ U) (h : prS F w z = z) :
    ∃ a ∈ U, pr w a = a ∧ z = inJ p D ρ a := by
  obtain ⟨a, ha⟩ := sub_sum_splittingProj F z
  have h0 : ∑ w' ∈ PlacesInOrbits (Γ := Γ) y, prS F w' z = 0 := Finset.sum_eq_zero fun w' hw' => by
    rw [← h, splittingProj_orthogonal F (ne_W hw hw') z]
  rw [h0, sub_zero] at ha
  subst ha
  refine ⟨a, (inJ_mem_SpU_iff F a).1 hz, inJ_injective F ?_, rfl⟩
  rw [← splittingProj_inclusion F, h]

theorem exists_splittingProj_eq_of_components (f : Y → Sp p D ρ) (h1 : ∀ w, f w ∈ SpU p D ρ U) (h2 : ∀ w, prS F w (f w) = f w) :
    ∃ z ∈ SpU p D ρ U, ∀ w, prS F w z = f w := by
  have hoff := fun w (hw : w ∉ PlacesInOrbits (Γ := Γ) y) => off_W F hw (h1 w) (h2 w)
  let b : Y → J := fun w => if hw : w ∈ PlacesInOrbits (Γ := Γ) y then 0 else (hoff w hw).choose
  obtain ⟨a, ha, hb⟩ := F.glue b fun w => by
    by_cases hw : w ∈ PlacesInOrbits (Γ := Γ) y
    · simp [b, hw]
    · simp only [b, hw, dif_neg, not_false_eq_true]
      exact ⟨(hoff w hw).choose_spec.2.1, (hoff w hw).choose_spec.1⟩
  refine ⟨∑ w ∈ PlacesInOrbits (Γ := Γ) y, f w + inJ p D ρ a, Submodule.add_mem _ (Submodule.sum_mem _ fun w _ => h1 w)
    ((inJ_mem_SpU_iff F a).2 ha), fun w => ?_⟩
  rw [map_add, map_sum, splittingProj_inclusion, hb]
  by_cases hw : w ∈ PlacesInOrbits (Γ := Γ) y
  · rw [Finset.sum_eq_single w (fun w' _ e => by rw [← h2 w', splittingProj_orthogonal F (Ne.symm e)])
      (fun h => absurd hw h), h2]
    simp [b, hw]
  · have h0 : ∑ w' ∈ PlacesInOrbits (Γ := Γ) y, prS F w (f w') = 0 := Finset.sum_eq_zero fun w' hw' => by
      rw [← h2 w', splittingProj_orthogonal F (ne_W hw hw').symm]
    rw [h0, zero_add]
    simp only [b, hw, dif_neg, not_false_eq_true]
    exact (hoff w hw).choose_spec.2.2.symm
end StabilizerModules
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace StabilizerModules
open AugmentationSequences
section
variable {Γ : Type} [Group Γ] [Fintype Γ] {M : Type} [AddCommGroup M]
def cf (f : Γ → M) : IntegralGroupRing₂ Γ →+ M :=
  AddMonoidHom.mk' (fun x => ∑ γ : Γ, x.coeff γ • f γ) fun a b => by
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
theorem groupRingExtend_of (f : Γ → M) (γ : Γ) : cf f (o γ) = f γ := by
  simp [cf, o, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
theorem groupRing_addHom_ext {f g : IntegralGroupRing₂ Γ →+ M} (h : ∀ γ, f (o γ) = g (o γ)) (x : IntegralGroupRing₂ Γ) : f x = g x :=
  IntegralGroupRing₂.ind (q := fun x => f x = g x) x h (fun a b ha hb => by rw [map_add, map_add, ha, hb])
    fun n a ha => by rw [map_zsmul, map_zsmul, ha]
def piS (S : Subgroup Γ) : IntegralGroupRing₂ Γ →+ IntegralGroupRing₂ Γ := cf fun γ => if γ ∈ S then o γ else 0
def aug : IntegralGroupRing₂ Γ →+ ℤ := cf fun _ => 1
theorem subgroupProj_of (S : Subgroup Γ) (γ : Γ) : piS S (o γ) = if γ ∈ S then o γ else 0 := groupRingExtend_of _ γ
theorem aug_o (γ : Γ) : aug (o γ) = 1 := groupRingExtend_of _ γ
theorem aug_one : aug (1 : IntegralGroupRing₂ Γ) = 1 := by rw [← map_one (o (Γ := Γ)), aug_o]
theorem subgroupProj_one (S : Subgroup Γ) : piS S 1 = 1 := by
  rw [← map_one (o (Γ := Γ)), subgroupProj_of, if_pos S.one_mem]
theorem o_smul_o (g γ : Γ) : o g • o γ = o (g * γ) := by rw [smul_eq_mul, map_mul]
theorem subgroupProj_smul {S : Subgroup Γ} {s : Γ} (hs : s ∈ S) (x : IntegralGroupRing₂ Γ) : piS S (o s • x) = o s • piS S x := by
  refine groupRing_addHom_ext (f := (piS S).comp (StabilizerModules.oH s)) (g := (StabilizerModules.oH s).comp (piS S)) (fun γ => ?_) x
  simp only [AddMonoidHom.comp_apply, StabilizerModules.groupElementAddHom_apply₂, o_smul_o, subgroupProj_of, S.mul_mem_cancel_left hs]
  split_ifs
  · rw [o_smul_o]
  · simp
theorem aug_smul (s : Γ) (x : IntegralGroupRing₂ Γ) : aug (o s • x) = aug x := by
  refine groupRing_addHom_ext (f := aug.comp (StabilizerModules.oH s)) (g := aug) (fun γ => ?_) x
  simp only [AddMonoidHom.comp_apply, StabilizerModules.groupElementAddHom_apply₂, o_smul_o, aug_o]
theorem subgroupProj_idempotent (S : Subgroup Γ) (x : IntegralGroupRing₂ Γ) : piS S (piS S x) = piS S x := by
  refine groupRing_addHom_ext (f := (piS S).comp (piS S)) (g := piS S) (fun γ => ?_) x
  simp only [AddMonoidHom.comp_apply, subgroupProj_of]
  split_ifs
  · rw [subgroupProj_of, if_pos ‹_›]
  · simp
theorem subgroupProj_norm_smul {S S' : Subgroup Γ} (h : S' ≤ S) (x : IntegralGroupRing₂ Γ) : piS S (GroupRingNormElement₂ S' • x) = GroupRingNormElement₂ S' • piS S x := by
  rw [TateCohomologyHigman.nm_smul, TateCohomologyHigman.nm_smul, map_sum]
  exact Finset.sum_congr rfl fun g _ => subgroupProj_smul (h g.2) x
theorem augmentation_norm_smul (S : Subgroup Γ) (x : IntegralGroupRing₂ Γ) : aug (GroupRingNormElement₂ S • x) = Nat.card S * aug x := by
  rw [TateCohomologyHigman.nm_smul, map_sum]
  simp only [aug_smul, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, nsmul_eq_mul]
end

section
variable {Γ H : Type} [Group Γ] [Group H] [Fintype Γ] {J I : Type} [AddCommGroup J] [Module (IntegralGroupRing₂ Γ) J]
  {p : H →* Γ} {D : I → Subgroup H} {ρ : I → H → J}

theorem norm_smul_localCocycle_eq_transfer (i : I) {S : Subgroup H} (hS : S ≤ D i) (g : D i) (hg : (g : H) ∈ S) {x : J}
    (hv : IsTransferImage p (ρ i) S g x) : GroupRingNormElement₂ (S.map p) • dd p D ρ i g = inJ p D ρ x := by
  obtain ⟨t, ht, rfl⟩ := hv
  let e : Γ → Sp p D ρ := fun γ => if h : t γ ∈ D i then dd p D ρ i ⟨t γ, h⟩ else 0
  have hpg : p g ∈ S.map p := Subgroup.mem_map_of_mem p hg
  have key : ∀ γ ∈ S.map p, o γ • dd p D ρ i g =
      inJ p D ρ (ρ i (t γ * g * (t (γ * p g))⁻¹)) + e (γ * p g) - e γ := fun γ hγ => by
    obtain ⟨h1, h2⟩ := ht γ hγ
    obtain ⟨h3, h4⟩ := ht _ (mul_mem hγ hpg)
    have m1 := hS h1
    have m3 := hS h3
    have hn : t γ * g * (t (γ * p g))⁻¹ ∈ D i := mul_mem (mul_mem m1 g.2) (inv_mem m3)
    have pn : p (t γ * g * (t (γ * p g))⁻¹) = 1 := by
      rw [map_mul, map_mul, map_inv, h2, h4]; group
    have a1 := universalCocycle_mul (p := p) (ρ := ρ) i ⟨t γ, m1⟩ g
    have a2 := universalCocycle_mul (p := p) (ρ := ρ) i ⟨_, hn⟩ ⟨t (γ * p g), m3⟩
    have a3 := dd_eq_inJ_of_mem_ker (p := p) (ρ := ρ) i ⟨_, hn⟩ pn
    have a4 : (⟨_, hn⟩ * ⟨t (γ * p g), m3⟩ : D i) = ⟨t γ, m1⟩ * g := Subtype.ext (by simp)
    rw [a4, a3, a1] at a2
    simp only [pn, map_one, one_smul, h2] at a2
    simp only [e, dif_pos m1, dif_pos m3]
    rw [eq_sub_iff_add_eq, add_comm]
    exact a2
  have perm : ∑ γ ∈ Finset.univ.filter (· ∈ S.map p), e (γ * p g) =
      ∑ γ ∈ Finset.univ.filter (· ∈ S.map p), e γ := by
    refine Finset.sum_nbij' (fun γ => γ * p g) (fun γ => γ * (p g)⁻¹) ?_ ?_ ?_ ?_ ?_
    · intro γ h
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, mul_mem (Finset.mem_filter.1 h).2 hpg⟩
    · intro γ h
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, mul_mem (Finset.mem_filter.1 h).2 (inv_mem hpg)⟩
    · intro γ _; simp
    · intro γ _; simp
    · intro γ _; rfl
  rw [GroupRingNormElement₂, Finset.sum_smul, Finset.sum_congr rfl fun γ h => key γ (Finset.mem_filter.1 h).2,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, perm, add_sub_cancel_right, map_sum]

theorem exists_isTransferImage₃ (r : H → J) (S : Subgroup H) (g : H) : ∃ x, IsTransferImage p r S g x := by
  have h : ∀ γ ∈ S.map p, ∃ t ∈ S, p t = γ := fun γ hγ => Subgroup.mem_map.1 hγ
  exact ⟨_, fun γ => if hγ : γ ∈ S.map p then (h γ hγ).choose else 1,
    fun γ hγ => by simpa only [dif_pos hγ] using (h γ hγ).choose_spec, rfl⟩
end
end StabilizerModules
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace StabilizerModules
open AugmentationSequences
variable {l : ℕ} {Γ H : Type} [Group Γ] [Group H] [Fintype Γ] {p : H →* Γ} {X J Kx Y T R : Type}
  [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X] [AddCommGroup J] [Module (IntegralGroupRing₂ Γ) J] [AddCommGroup Kx] [Module (IntegralGroupRing₂ Γ) Kx]
  [MulAction Γ Y] [Fintype T] [Fintype R] {r : H → X} {Φ : J →ₗ[IntegralGroupRing₂ Γ] X} {κ : Kx →ₗ[IntegralGroupRing₂ Γ] J}
  {pr : Y → J →+ J} {U : Submodule (IntegralGroupRing₂ Γ) J} {D : T → Subgroup H} {y : T → Y} {ρ : T → H → J} {c : R → H}

def sc (p : H →* Γ) (D : T → Subgroup H) (i : T) (δ : Γ) : D i :=
  if h : δ ∈ (D i).map p then ⟨(Subgroup.mem_map.1 h).choose, (Subgroup.mem_map.1 h).choose_spec.1⟩ else 1
theorem p_sc (i : T) {δ : Γ} (h : δ ∈ (D i).map p) : p (sc p D i δ) = δ := by
  simp only [sc, dif_pos h]; exact (Subgroup.mem_map.1 h).choose_spec.2
theorem sc_off (i : T) {δ : Γ} (h : δ ∉ (D i).map p) : sc p D i δ = 1 := dif_neg h
def muS (p : H →* Γ) (D : T → Subgroup H) (ρ : T → H → J) (i : T) : IntegralGroupRing₂ Γ →+ Sp p D ρ :=
  cf fun δ => dd p D ρ i (sc p D i δ)
theorem cocycleSection_of (i : T) (δ : Γ) : muS p D ρ i (o δ) = dd p D ρ i (sc p D i δ) := groupRingExtend_of _ δ

theorem eps_mu (i : T) (x : IntegralGroupRing₂ Γ) : eps p D ρ i (muS p D ρ i x) =
    piS ((D i).map p) x - aug (piS ((D i).map p) x) • (1 : IntegralGroupRing₂ Γ) := by
  refine IntegralGroupRing₂.ind (q := fun x => eps p D ρ i (muS p D ρ i x) =
    piS ((D i).map p) x - aug (piS ((D i).map p) x) • (1 : IntegralGroupRing₂ Γ)) x (fun γ => ?_) (fun a b ha hb => ?_)
    (fun n a ha => ?_)
  · rw [cocycleSection_of, localAugmentation_universalCocycle, if_pos rfl, subgroupProj_of]
    by_cases h : γ ∈ (D i).map p
    · rw [if_pos h, p_sc i h, aug_o, one_smul]
    · rw [if_neg h, sc_off i h]; simp
  · simp only [map_add, ha, hb, add_smul]; abel
  · simp only [map_zsmul, ha, smul_sub, smul_assoc]

variable (F : Form l p r Φ κ pr U D y ρ c) (i : T)
include F
theorem splittingProj_localCocycle_self (g : D i) : prS F (y i) (dd p D ρ i g) = dd p D ρ i g := by
  have := splittingProj_smul_localCocycle F (y i) 1 i g
  simpa only [o_one_smul, one_smul, if_true] using this
theorem splittingProj_smul_of_smul_eq {w : Y} {s : Γ} (hs : s • w = w) (z : Sp p D ρ) : prS F w (o s • z) = o s • prS F w z := by
  rw [smul_splittingProj, hs]
theorem splittingProj_norm_smul {w : Y} {S : Subgroup Γ} (hS : ∀ s ∈ S, s • w = w) (z : Sp p D ρ) :
    prS F w (GroupRingNormElement₂ S • z) = GroupRingNormElement₂ S • prS F w z := by
  rw [TateCohomologyHigman.nm_smul, TateCohomologyHigman.nm_smul, map_sum]
  exact Finset.sum_congr rfl fun g _ => splittingProj_smul_of_smul_eq F (hS g g.2) z
theorem smul_place_eq_iff_mem_map_decomposition₂ {γ : Γ} : γ • y i = y i ↔ γ ∈ (D i).map p := by
  rw [← F.stab]; exact MulAction.mem_stabilizer_iff.symm

theorem splittingProj_cocycleSection (x : IntegralGroupRing₂ Γ) : prS F (y i) (muS p D ρ i x) = muS p D ρ i x := by
  refine groupRing_addHom_ext (f := (prS F (y i)).comp (muS p D ρ i)) (g := muS p D ρ i) (fun γ => ?_) x
  simp only [AddMonoidHom.comp_apply, cocycleSection_of, splittingProj_localCocycle_self F i]

theorem localAugmentation_splittingProj (z : Sp p D ρ) : eps p D ρ i (prS F (y i) z) = piS ((D i).map p) (eps p D ρ i z) := by
  refine Sp.extA (f := (eps p D ρ i).toAddMonoidHom.comp (prS F (y i)))
    (g := (piS ((D i).map p)).comp (eps p D ρ i).toAddMonoidHom) (fun a => ?_) (fun γ i' g => ?_) z
  · simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, splittingProj_inclusion, eps_inJ, map_zero]
  · simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, splittingProj_smul_localCocycle, map_smul, localAugmentation_universalCocycle]
    by_cases e : i' = i
    · subst e
      have hg : p g ∈ (D i').map p := Subgroup.mem_map_of_mem p g.2
      have h1 : o γ • (o (p g) - 1 : IntegralGroupRing₂ Γ) = o (γ * p g) - o γ := by
        rw [smul_sub, o_smul_o, smul_eq_mul, mul_one]
      rw [if_pos rfl, h1, map_sub, subgroupProj_of, subgroupProj_of, Subgroup.mul_mem_cancel_right _ hg]
      by_cases h : γ • y i' = y i'
      · have h' := (smul_place_eq_iff_mem_map_decomposition₂ F i').1 h
        rw [if_pos h, if_pos h', if_pos h', map_smul, localAugmentation_universalCocycle, if_pos rfl, h1]
      · have h' := fun q => h ((smul_place_eq_iff_mem_map_decomposition₂ F i').2 q)
        rw [if_neg h, if_neg h', if_neg h']; simp
    · rw [if_neg e, smul_zero, map_zero]
      split_ifs with h
      · exact absurd (F.y_inj _ _ _ h) e
      · rw [map_zero]
      
theorem eps_other {i' : T} (e : i ≠ i') (z : Sp p D ρ) : eps p D ρ i' (prS F (y i) z) = 0 := by
  refine Sp.extA (f := (eps p D ρ i').toAddMonoidHom.comp (prS F (y i))) (g := 0) (fun a => ?_)
    (fun γ i₂ g => ?_) z
  · simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, splittingProj_inclusion, eps_inJ,
      AddMonoidHom.zero_apply]
  · simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, splittingProj_smul_localCocycle, AddMonoidHom.zero_apply]
    split_ifs with h
    · have := F.y_inj _ _ _ h
      subst this
      rw [map_smul, localAugmentation_universalCocycle, if_neg e, smul_zero]
    · rw [map_zero]

omit F in
theorem aug_eps (z : Sp p D ρ) : aug (eps p D ρ i z) = 0 := by
  refine Sp.extA (f := aug.comp (eps p D ρ i).toAddMonoidHom) (g := 0) (fun a => ?_)
    (fun γ i₂ g => ?_) z
  · simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, eps_inJ, map_zero,
      AddMonoidHom.zero_apply]
  · simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, map_smul, aug_smul, localAugmentation_universalCocycle,
      AddMonoidHom.zero_apply]
    split_ifs
    · rw [map_sub, aug_o, aug_one, sub_self]
    · rw [map_zero]

theorem exists_eq_inclusion_of_localAugmentation_eq_zero {z : Sp p D ρ} (hz : prS F (y i) z = z) (he : eps p D ρ i z = 0) :
    ∃ u, pr (y i) u = u ∧ z = inJ p D ρ u := by
  obtain ⟨u, rfl⟩ := mem_range_inJ_of_eps_eq_zero (p := p) (D := D) (ρ := ρ) (z := z) fun i' => by
    by_cases e : i = i'
    · rw [← e]; exact he
    · rw [← hz]; exact eps_other F i e z
  exact ⟨u, inJ_injective F (by rw [← splittingProj_inclusion F, hz]), rfl⟩

omit F in
theorem map_S {Sb : Subgroup Γ} (hS : Sb ≤ (D i).map p) : (Sb.comap p ⊓ D i).map p = Sb := by
  ext γ
  constructor
  · rintro ⟨g, h, rfl⟩
    exact (Subgroup.mem_inf.1 h).1
  · intro h
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.1 (hS h)
    exact Subgroup.mem_map_of_mem p (Subgroup.mem_inf.2 ⟨h, hg⟩)
omit F in
theorem ker_S (Sb : Subgroup Γ) : D i ⊓ p.ker ≤ Sb.comap p ⊓ D i := fun g h => by
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 h
  refine Subgroup.mem_inf.2 ⟨?_, h1⟩
  rw [Subgroup.mem_comap, MonoidHom.mem_ker.1 h2]; exact Sb.one_mem

theorem component_invariant_eq_norm {Sb : Subgroup Γ} (hS : Sb ≤ (D i).map p) (a : Sp p D ρ) (ha : prS F (y i) a = a)
    (hinv : ∀ s ∈ Sb, o s • a = a) : ∃ b, prS F (y i) b = b ∧ a = GroupRingNormElement₂ Sb • b := by
  have hst : ∀ s ∈ Sb, s • y i = y i := fun s hs => (smul_place_eq_iff_mem_map_decomposition₂ F i).2 (hS hs)
  have hx : piS ((D i).map p) (eps p D ρ i a) = eps p D ρ i a := by rw [← localAugmentation_splittingProj F, ha]
  obtain ⟨b0, hb0⟩ := (AbstractTraceModEll.nb_of_satisfiesHigman Sb AbstractTraceModEll.satisfiesHigman_integralGroupRing).1 (eps p D ρ i a)
    (fun s hs => by rw [← map_smul, hinv s hs])
  have hb : eps p D ρ i a = GroupRingNormElement₂ Sb • piS ((D i).map p) b0 := by rw [← subgroupProj_norm_smul hS, ← hb0, hx]
  have hcard : aug (piS ((D i).map p) b0) = 0 := by
    have := augmentation_norm_smul Sb (piS ((D i).map p) b0)
    rw [← hb, aug_eps] at this
    have hc : (Nat.card Sb : ℤ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
    exact (mul_eq_zero.1 this.symm).resolve_left hc
  have he : eps p D ρ i (a - GroupRingNormElement₂ Sb • muS p D ρ i b0) = 0 := by
    rw [map_sub, map_smul, eps_mu, hcard, zero_smul, sub_zero, ← hb, sub_self]
  have hz : prS F (y i) (a - GroupRingNormElement₂ Sb • muS p D ρ i b0) = a - GroupRingNormElement₂ Sb • muS p D ρ i b0 := by
    rw [map_sub, splittingProj_norm_smul F hst, ha, splittingProj_cocycleSection]
  obtain ⟨u, hu, e⟩ := exists_eq_inclusion_of_localAugmentation_eq_zero F i hz he
  have hinvu : ∀ s ∈ Sb, o s • u = u := fun s hs => inJ_injective F (by
    rw [map_smul, ← e, smul_sub, hinv s hs, TateCohomologyHigman.of_smul_normElement_smul₂ hs])
  obtain ⟨g, hg, hv⟩ := F.locS i (Sb.comap p ⊓ D i) inf_le_right (ker_S i Sb) u hu
    fun s hs => hinvu _ (Subgroup.mem_inf.1 hs).1
  have hgD := (Subgroup.mem_inf.1 hg).2
  have hN := norm_smul_localCocycle_eq_transfer (p := p) (ρ := ρ) i (S := Sb.comap p ⊓ D i) inf_le_right ⟨g, hgD⟩ hg hv
  rw [map_S i hS] at hN
  refine ⟨muS p D ρ i b0 + dd p D ρ i ⟨g, hgD⟩, by rw [map_add, splittingProj_cocycleSection, splittingProj_localCocycle_self], ?_⟩
  rw [smul_add, hN, ← e]; abel
end StabilizerModules
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace StabilizerModules
open AugmentationSequences
variable {l : ℕ} {Γ H : Type} [Group Γ] [Group H] [Fintype Γ] {p : H →* Γ} {X J Kx Y T R : Type}
  [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X] [AddCommGroup J] [Module (IntegralGroupRing₂ Γ) J] [AddCommGroup Kx] [Module (IntegralGroupRing₂ Γ) Kx]
  [MulAction Γ Y] [Fintype T] [Fintype R] {r : H → X} {Φ : J →ₗ[IntegralGroupRing₂ Γ] X} {κ : Kx →ₗ[IntegralGroupRing₂ Γ] J}
  {pr : Y → J →+ J} {U : Submodule (IntegralGroupRing₂ Γ) J} {D : T → Subgroup H} {y : T → Y} {ρ : T → H → J} {c : R → H}

def ClW (F : Form l p r Φ κ pr U D y ρ c) (w : Y) (S : Subgroup Γ) : AddSubgroup (Sp p D ρ) :=
  AddSubgroup.closure {x | ∃ g ∈ S, ∃ b, prS F w b = b ∧ x = o g • b - b}

variable (F : Form l p r Φ κ pr U D y ρ c) (i : T) {Sb : Subgroup Γ}
theorem cl_gen {w : Y} {S : Subgroup Γ} {g : Γ} (hg : g ∈ S) {b : Sp p D ρ} (hb : prS F w b = b) :
    o g • b - b ∈ ClW F w S := AddSubgroup.subset_closure ⟨g, hg, b, hb, rfl⟩

theorem cl_fix {w : Y} {S : Subgroup Γ} (hS : ∀ s ∈ S, s • w = w) {z : Sp p D ρ} (hz : z ∈ ClW F w S) :
    prS F w z = z := by
  induction hz using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨g, hg, b, hb, rfl⟩ := hx
    rw [map_sub, splittingProj_smul_of_smul_eq F (hS g hg), hb]
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb]
  | neg a _ ha => rw [map_neg, ha]

theorem norm_smul_eq_zero_of_mem_componentAugmentation {w : Y} {S : Subgroup Γ} {z : Sp p D ρ} (hz : z ∈ ClW F w S) : GroupRingNormElement₂ S • z = 0 := by
  induction hz using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨g, hg, b, hb, rfl⟩ := hx
    rw [smul_sub, TateCohomologyHigman.normElement_smul_of_smul₂ hg, sub_self]
  | zero => exact smul_zero _
  | add a b _ _ ha hb => rw [smul_add, ha, hb, add_zero]
  | neg a _ ha => rw [smul_neg, ha, neg_zero]

theorem localCocycle_mul_sub_mem_componentAugmentation (g h : D i) (hg : p g ∈ Sb) :
    dd p D ρ i (g * h) - dd p D ρ i g - dd p D ρ i h ∈ ClW F (y i) Sb := by
  have := cl_gen F hg (splittingProj_localCocycle_self F i h)
  convert this using 1
  rw [universalCocycle_mul]; abel

def CocyclesModAugmentation (F : Form l p r Φ κ pr U D y ρ c) (i : T) (Sb : Subgroup Γ) : AddSubgroup (Sp p D ρ) where
  carrier := {z | prS F (y i) z = z ∧ ∃ g : D i, p g ∈ Sb ∧ z - dd p D ρ i g ∈ ClW F (y i) Sb}
  zero_mem' := ⟨map_zero _, 1, by simp [Sb.one_mem], by rw [universalCocycle_one₃, sub_zero]; exact zero_mem _⟩
  add_mem' := by
    rintro a b ⟨h1, g1, m1, c1⟩ ⟨h2, g2, m2, c2⟩
    refine ⟨by rw [map_add, h1, h2], g1 * g2, by simpa using mul_mem m1 m2, ?_⟩
    have := sub_mem (add_mem c1 c2) (localCocycle_mul_sub_mem_componentAugmentation F i g1 g2 m1)
    convert this using 1
    abel
  neg_mem' := by
    rintro a ⟨h1, g, m, c1⟩
    refine ⟨by rw [map_neg, h1], g⁻¹, by simpa using m, ?_⟩
    have h := localCocycle_mul_sub_mem_componentAugmentation F i g g⁻¹ m
    rw [mul_inv_cancel, universalCocycle_one₃] at h
    have := add_mem (neg_mem c1) h
    convert this using 1
    abel

theorem C_le_E (hS : Sb ≤ (D i).map p) {z : Sp p D ρ} (hz : z ∈ ClW F (y i) Sb) : z ∈ CocyclesModAugmentation F i Sb :=
  ⟨cl_fix F (fun s hs => (smul_place_eq_iff_mem_map_decomposition₂ F i).2 (hS hs)) hz, 1, by simp [Sb.one_mem], by rwa [universalCocycle_one₃, sub_zero]⟩
theorem localCocycle_mem_cocyclesModAugmentation (g : D i) (hg : p g ∈ Sb) : dd p D ρ i g ∈ CocyclesModAugmentation F i Sb :=
  ⟨splittingProj_localCocycle_self F i g, g, hg, by rw [sub_self]; exact zero_mem _⟩

theorem cl_eps (hS : Sb ≤ (D i).map p) {x : IntegralGroupRing₂ Γ}
    (hx : x ∈ AddSubgroup.closure {x | ∃ g ∈ Sb, ∃ b : IntegralGroupRing₂ Γ, x = o g • b - b}) :
    ∃ z ∈ CocyclesModAugmentation F i Sb, eps p D ρ i z = piS ((D i).map p) x := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨s, hs, b, rfl⟩ := hx
    have hm : p (sc p D i s) = s := p_sc i (hS hs)
    refine ⟨(o s • muS p D ρ i b - muS p D ρ i b) + aug (piS ((D i).map p) b) • dd p D ρ i (sc p D i s),
      add_mem (C_le_E F i hS (cl_gen F hs (splittingProj_cocycleSection F i b)))
        (zsmul_mem (localCocycle_mem_cocyclesModAugmentation F i _ (by rw [hm]; exact hs)) _), ?_⟩
    rw [map_add, map_sub, map_smul, eps_mu, map_zsmul, localAugmentation_universalCocycle, if_pos rfl, hm, map_sub, subgroupProj_smul (hS hs)]
    have e1 : o s • (aug (piS ((D i).map p) b) • (1 : IntegralGroupRing₂ Γ)) = aug (piS ((D i).map p) b) • o s := by
      rw [smul_comm, smul_eq_mul, mul_one]
    rw [smul_sub, e1, smul_sub]; abel
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨z, hz, e⟩ := ha
    obtain ⟨z', hz', e'⟩ := hb
    exact ⟨z + z', add_mem hz hz', by rw [map_add, map_add, e, e']⟩
  | neg a _ ha =>
    obtain ⟨z, hz, e⟩ := ha
    exact ⟨-z, neg_mem hz, by rw [map_neg, map_neg, e]⟩

theorem localCocycle_mem_componentAugmentation_of_transfer_zero (g : D i) (hg : p g ∈ Sb) (hv : IsTransferImage p (ρ i) (Sb.comap p ⊓ D i) g 0) :
    dd p D ρ i g ∈ ClW F (y i) Sb := by
  have hc := F.locI i (Sb.comap p ⊓ D i) inf_le_right (ker_S i Sb) g (Subgroup.mem_inf.2 ⟨hg, g.2⟩) hv
  let q := QuotientAddGroup.mk' (ClW F (y i) Sb)
  have hq : ∀ z, q z = 0 ↔ z ∈ ClW F (y i) Sb := fun z => QuotientAddGroup.eq_zero_iff z
  have hi : ∀ g : ↥(Sb.comap p ⊓ D i), (g : H) ∈ D i := fun g => (Subgroup.mem_inf.1 g.2).2
  have hp : ∀ g : ↥(Sb.comap p ⊓ D i), p (g : H) ∈ Sb := fun g => (Subgroup.mem_inf.1 g.2).1
  let φ : ↥(Sb.comap p ⊓ D i) →* Multiplicative (Sp p D ρ ⧸ ClW F (y i) Sb) :=
    MonoidHom.mk' (fun g => Multiplicative.ofAdd (q (dd p D ρ i ⟨g, hi g⟩))) fun a b => by
      rw [← ofAdd_add, ← map_add]
      congr 1
      refine sub_eq_zero.1 ?_
      rw [← map_sub, hq]
      have := localCocycle_mul_sub_mem_componentAugmentation F i ⟨a, hi a⟩ ⟨b, hi b⟩ (hp a)
      rw [sub_sub] at this
      exact this
  have hle : Subgroup.closure (CommutatorSet₃ (Sb.comap p ⊓ D i) ∪ {n | n ∈ D i ∧ p n = 1 ∧ ρ i n = 0}) ≤
      φ.ker.map (Sb.comap p ⊓ D i).subtype := by
    refine (Subgroup.closure_le _).2 ?_
    rintro x (⟨a, ha, b, hb, rfl⟩ | ⟨hn, h1, h0⟩)
    · refine ⟨⟨a, ha⟩ * ⟨b, hb⟩ * ⟨a, ha⟩⁻¹ * ⟨b, hb⟩⁻¹, ?_, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker]
      simp only [map_mul, map_inv]
      rw [mul_comm (φ ⟨a, ha⟩), mul_inv_cancel_right, mul_inv_cancel]
    · refine ⟨⟨x, Subgroup.mem_inf.2 ⟨by rw [Subgroup.mem_comap, h1]; exact Sb.one_mem, hn⟩⟩, ?_, rfl⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker]
      have e := dd_eq_inJ_of_mem_ker (p := p) (ρ := ρ) i ⟨x, hn⟩ h1
      rw [show ρ i (⟨x, hn⟩ : D i) = 0 from h0, map_zero] at e
      change Multiplicative.ofAdd (q (dd p D ρ i ⟨x, hn⟩)) = 1
      rw [e, map_zero]; rfl
  obtain ⟨g', hg', e⟩ := hle hc
  have h2 : q (dd p D ρ i ⟨g', hi g'⟩) = 0 := Multiplicative.ofAdd.injective hg'
  rw [hq] at h2
  have e3 : (⟨g', hi g'⟩ : D i) = g := Subtype.ext e
  rwa [e3] at h2

theorem mem_componentAugmentation_of_norm_eq_zero (hS : Sb ≤ (D i).map p) (a : Sp p D ρ) (ha : prS F (y i) a = a) (hN : GroupRingNormElement₂ Sb • a = 0) :
    a ∈ ClW F (y i) Sb := by
  have hx : piS ((D i).map p) (eps p D ρ i a) = eps p D ρ i a := by rw [← localAugmentation_splittingProj F, ha]
  have hNx : GroupRingNormElement₂ Sb • eps p D ρ i a = 0 := by rw [← map_smul, hN, map_zero]
  obtain ⟨z, hz, ez⟩ := cl_eps F i hS ((AbstractTraceModEll.nb_of_satisfiesHigman Sb AbstractTraceModEll.satisfiesHigman_integralGroupRing).2 _ hNx)
  rw [hx] at ez
  have he : eps p D ρ i (a - z) = 0 := by rw [map_sub, ez, sub_self]
  have hz' : prS F (y i) (a - z) = a - z := by rw [map_sub, ha, hz.1]
  obtain ⟨u, hu, e⟩ := exists_eq_inclusion_of_localAugmentation_eq_zero F i hz' he
  obtain ⟨n, hnD, hn1, hnu⟩ := (F.ρ_range i u).1 hu
  have e2 : a = z + dd p D ρ i ⟨n, hnD⟩ := by
    rw [dd_eq_inJ_of_mem_ker i ⟨n, hnD⟩ hn1]
    change a = z + inJ p D ρ (ρ i n)
    rw [hnu, ← e]; abel
  have hE : a ∈ CocyclesModAugmentation F i Sb := by
    rw [e2]; exact add_mem hz (localCocycle_mem_cocyclesModAugmentation F i _ (by simp [hn1]))
  obtain ⟨-, g, hg, hc⟩ := hE
  have hNd : GroupRingNormElement₂ Sb • dd p D ρ i g = 0 := by
    have := norm_smul_eq_zero_of_mem_componentAugmentation F hc
    rwa [smul_sub, hN, zero_sub, neg_eq_zero] at this
  obtain ⟨x, hv⟩ := exists_isTransferImage₃ (p := p) (ρ i) (Sb.comap p ⊓ D i) g
  have hN2 := norm_smul_localCocycle_eq_transfer (p := p) (ρ := ρ) i (S := Sb.comap p ⊓ D i) inf_le_right g
    (Subgroup.mem_inf.2 ⟨hg, g.2⟩) hv
  rw [map_S i hS, hNd] at hN2
  have hx0 : x = 0 := inJ_injective F (by rw [← hN2, map_zero])
  subst hx0
  have := add_mem hc (localCocycle_mem_componentAugmentation_of_transfer_zero F i g hg hv)
  rwa [sub_add_cancel] at this
end StabilizerModules
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology
namespace StabilizerModules
open AugmentationSequences
variable {l : ℕ} {Γ H : Type} [Group Γ] [Group H] [Fintype Γ] {p : H →* Γ} {X J Kx Y T R : Type}
  [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X] [AddCommGroup J] [Module (IntegralGroupRing₂ Γ) J] [AddCommGroup Kx] [Module (IntegralGroupRing₂ Γ) Kx]
  [MulAction Γ Y] [Fintype T] [Fintype R] {r : H → X} {Φ : J →ₗ[IntegralGroupRing₂ Γ] X} {κ : Kx →ₗ[IntegralGroupRing₂ Γ] J}
  {pr : Y → J →+ J} {U : Submodule (IntegralGroupRing₂ Γ) J} {D : T → Subgroup H} {y : T → Y} {ρ : T → H → J} {c : R → H}

def cj (γ : Γ) (Q : Subgroup Γ) : Subgroup Γ := Q.comap (MulAut.conj γ).toMonoidHom
theorem mem_conjSubgroup_iff₈ {γ s : Γ} {Q : Subgroup Γ} : s ∈ cj γ Q ↔ γ * s * γ⁻¹ ∈ Q := Iff.rfl

theorem norm_conjSubgroup_smul {A : Type} [AddCommGroup A] [Module (IntegralGroupRing₂ Γ) A] (γ : Γ) (Q : Subgroup Γ) (a : A) :
    GroupRingNormElement₂ (cj γ Q) • o γ⁻¹ • a = o γ⁻¹ • GroupRingNormElement₂ Q • a := by
  unfold GroupRingNormElement₂
  rw [Finset.sum_smul, Finset.sum_smul, Finset.smul_sum]
  refine Finset.sum_nbij' (fun s => γ * s * γ⁻¹) (fun q => γ⁻¹ * q * γ) ?_ ?_ ?_ ?_ ?_
  · intro s h
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_conjSubgroup_iff₈.1 (Finset.mem_filter.1 h).2⟩
  · intro q h
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_conjSubgroup_iff₈.2 ?_⟩
    have := (Finset.mem_filter.1 h).2
    rwa [show γ * (γ⁻¹ * q * γ) * γ⁻¹ = q by group]
  · intro s _; group
  · intro q _; group
  · intro s _
    rw [o_smul_smul, o_smul_smul]
    congr 2
    group

variable (F : Form l p r Φ κ pr U D y ρ c)

def ClU (F : Form l p r Φ κ pr U D y ρ c) (w : Y) (S : Subgroup Γ) : AddSubgroup (Sp p D ρ) :=
  AddSubgroup.closure {x | ∃ g ∈ S, ∃ b ∈ SpU p D ρ U, prS F w b = b ∧ x = o g • b - b}

theorem fix_conj {w : Y} {z : Sp p D ρ} (h : prS F w z = z) (g : Γ) : prS F (g • w) (o g • z) = o g • z := by
  rw [← smul_splittingProj, h]

include F in
theorem conjSubgroup_le_map_decomposition₂ {γ : Γ} {i : T} {Q : Subgroup Γ} (hQ : Q ≤ MulAction.stabilizer Γ (γ • y i)) :
    cj γ Q ≤ (D i).map p := fun s hs => by
  refine (smul_place_eq_iff_mem_map_decomposition₂ F i).1 ?_
  have h : (γ * s * γ⁻¹) • γ • y i = γ • y i := hQ (mem_conjSubgroup_iff₈.1 hs)
  rw [← mul_smul, show γ * s * γ⁻¹ * γ = γ * s by group, mul_smul] at h
  exact smul_left_cancel γ h

theorem unitComponent_invariant_eq_norm (w : Y) (Q : Subgroup Γ) (hQ : Q ≤ MulAction.stabilizer Γ w) (a : Sp p D ρ)
    (ha1 : a ∈ SpU p D ρ U) (ha : prS F w a = a) (hinv : ∀ g ∈ Q, o g • a = a) :
    ∃ b ∈ SpU p D ρ U, prS F w b = b ∧ a = GroupRingNormElement₂ Q • b := by
  by_cases hw : w ∈ PlacesInOrbits (Γ := Γ) y
  · obtain ⟨γ, i, rfl⟩ := mem_Wf.1 hw
    have h1 : prS F (y i) (o γ⁻¹ • a) = o γ⁻¹ • a := by
      have := fix_conj F ha γ⁻¹
      rwa [inv_smul_smul] at this
    obtain ⟨b, hb, e⟩ := component_invariant_eq_norm F i (conjSubgroup_le_map_decomposition₂ F hQ) _ h1 fun s hs => by
      rw [o_smul_smul, show s * γ⁻¹ = γ⁻¹ * (γ * s * γ⁻¹) by group, ← o_smul_smul, hinv _ (mem_conjSubgroup_iff₈.1 hs)]
    have hb' := fix_conj F hb γ
    refine ⟨o γ • b, ?_, hb', ?_⟩
    · rw [← hb']; exact splittingProj_mem_of_mem_placesInOrbits F hw _
    · have e2 : o γ⁻¹ • a = o γ⁻¹ • GroupRingNormElement₂ Q • o γ • b := by
        rw [← norm_conjSubgroup_smul, NBGluingOverComponents.o_inv_smul]; exact e
      have := congrArg (fun z => o γ • z) e2
      simpa only [NBGluingOverComponents.o_smul_inv] using this
  · obtain ⟨u, hU, hu, rfl⟩ := off_W F hw ha1 ha
    have hinvu : ∀ g ∈ Q, o g • u = u := fun g hg => inJ_injective F (by rw [map_smul, hinv g hg])
    obtain ⟨b, hbU, hb, e⟩ := (F.unr w (fun i γ e => hw (mem_Wf.2 ⟨γ, i, e⟩)) Q hQ).1 u hU hu hinvu
    exact ⟨inJ p D ρ b, (inJ_mem_SpU_iff F b).2 hbU, by rw [splittingProj_inclusion, hb], by rw [← map_smul, ← e]⟩

theorem comp1 (w : Y) (Q : Subgroup Γ) (hQ : Q ≤ MulAction.stabilizer Γ w) (a : Sp p D ρ)
    (ha1 : a ∈ SpU p D ρ U) (ha : prS F w a = a) (hN : GroupRingNormElement₂ Q • a = 0) : a ∈ ClU F w Q := by
  by_cases hw : w ∈ PlacesInOrbits (Γ := Γ) y
  · obtain ⟨γ, i, rfl⟩ := mem_Wf.1 hw
    have h1 : prS F (y i) (o γ⁻¹ • a) = o γ⁻¹ • a := by
      have := fix_conj F ha γ⁻¹
      rwa [inv_smul_smul] at this
    have h2 := mem_componentAugmentation_of_norm_eq_zero F i (conjSubgroup_le_map_decomposition₂ F hQ) _ h1 (by rw [norm_conjSubgroup_smul, hN, smul_zero])
    have key : ∀ z ∈ ClW F (y i) (cj γ Q), o γ • z ∈ ClU F (γ • y i) Q := fun z hz => by
      induction hz using AddSubgroup.closure_induction with
      | mem x hx =>
        obtain ⟨s, hs, b, hb, rfl⟩ := hx
        have hb' := fix_conj F hb γ
        refine AddSubgroup.subset_closure ⟨_, mem_conjSubgroup_iff₈.1 hs, o γ • b, ?_, hb', ?_⟩
        · rw [← hb']; exact splittingProj_mem_of_mem_placesInOrbits F hw _
        · rw [smul_sub, o_smul_smul, o_smul_smul, show γ * s * γ⁻¹ * γ = γ * s by group]
      | zero => rw [smul_zero]; exact zero_mem _
      | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
      | neg a _ ha => rw [smul_neg]; exact neg_mem ha
    have := key _ h2
    rwa [NBGluingOverComponents.o_smul_inv] at this
  · obtain ⟨u, hU, hu, rfl⟩ := off_W F hw ha1 ha
    have hNu : GroupRingNormElement₂ Q • u = 0 := inJ_injective F (by rw [map_smul, hN, map_zero])
    have hc := (F.unr w (fun i γ e => hw (mem_Wf.2 ⟨γ, i, e⟩)) Q hQ).2 u hU hu hNu
    have key : ∀ v ∈ AddSubgroup.closure {x | ∃ g ∈ Q, ∃ b ∈ U, pr w b = b ∧ x = o g • b - b},
        inJ p D ρ v ∈ ClU F w Q := fun v hv => by
      induction hv using AddSubgroup.closure_induction with
      | mem x hx =>
        obtain ⟨g, hg, b, hbU, hb, rfl⟩ := hx
        exact AddSubgroup.subset_closure ⟨g, hg, inJ p D ρ b, (inJ_mem_SpU_iff F b).2 hbU, by rw [splittingProj_inclusion, hb],
          by rw [map_sub, map_smul]⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | neg a _ ha => rw [map_neg]; exact neg_mem ha
    exact key u hc

def prU (F : Form l p r Φ κ pr U D y ρ c) (w : Y) : SpU p D ρ U →+ SpU p D ρ U :=
  AddMonoidHom.mk' (fun a => ⟨prS F w a, splittingProj_mem_unitSubmodule F w a.2⟩) fun _ _ => Subtype.ext (map_add _ _ _)
theorem coe_unitSplittingProj (w : Y) (a : SpU p D ρ U) : (prU F w a : Sp p D ρ) = prS F w a := rfl

theorem cl_lift {w : Y} {S : Subgroup Γ} {z : Sp p D ρ} (hz : z ∈ ClU F w S) : ∃ h : z ∈ SpU p D ρ U,
    (⟨z, h⟩ : SpU p D ρ U) ∈ AddSubgroup.closure
      {x | ∃ g ∈ S, ∃ b : SpU p D ρ U, prU F w b = b ∧ x = o g • b - b} := by
  induction hz using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨g, hg, b, hbU, hb, rfl⟩ := hx
    exact ⟨Submodule.sub_mem _ (Submodule.smul_mem _ _ hbU) hbU, AddSubgroup.subset_closure
      ⟨g, hg, ⟨b, hbU⟩, Subtype.ext hb, rfl⟩⟩
  | zero => exact ⟨Submodule.zero_mem _, zero_mem _⟩
  | add a b _ _ ha hb =>
    obtain ⟨h, m⟩ := ha
    obtain ⟨h', m'⟩ := hb
    exact ⟨Submodule.add_mem _ h h', add_mem m m'⟩
  | neg a _ ha =>
    obtain ⟨h, m⟩ := ha
    exact ⟨Submodule.neg_mem _ h, neg_mem m⟩
end StabilizerModules

theorem nbSpU {l : ℕ} {Γ H : Type} [Group Γ] [Group H] [Fintype Γ] {p : H →* Γ} {X J Kx Y T R : Type}
    [AddCommGroup X] [Module (IntegralGroupRing₂ Γ) X] [AddCommGroup J] [Module (IntegralGroupRing₂ Γ) J] [AddCommGroup Kx]
    [Module (IntegralGroupRing₂ Γ) Kx] [MulAction Γ Y] [Fintype T] [Fintype R] {r : H → X} {Φ : J →ₗ[IntegralGroupRing₂ Γ] X}
    {κ : Kx →ₗ[IntegralGroupRing₂ Γ] J} {pr : Y → J →+ J} {U : Submodule (IntegralGroupRing₂ Γ) J} {D : T → Subgroup H} {y : T → Y}
    {ρ : T → H → J} {c : R → H} (F : Form l p r Φ κ pr U D y ρ c) (P : Subgroup Γ) :
    TateCohomologyVanishes₂ P (SpU p D ρ U) := by
  refine nBperm Γ P (SpU p D ρ U) Y (StabilizerModules.prU F) (fun g w a => Subtype.ext (StabilizerModules.smul_splittingProj F g w a))
    (fun w a => Subtype.ext (StabilizerModules.splittingProj_idempotent F w a))
    (fun a h => Subtype.ext (StabilizerModules.eq_zero_of_splittingProj_eq_zero F a fun w => congrArg Subtype.val (h w)))
    (fun f h => ?_) (fun w => ⟨fun a ha hi => ?_, fun a ha hN => ?_⟩)
  · obtain ⟨z, hz, e⟩ := StabilizerModules.exists_splittingProj_eq_of_components F (fun w => (f w : Sp p D ρ)) (fun w => (f w).2)
      fun w => congrArg Subtype.val (h w)
    exact ⟨⟨z, hz⟩, fun w => Subtype.ext (e w)⟩
  · obtain ⟨b, hb, hf, e⟩ := StabilizerModules.unitComponent_invariant_eq_norm F w _ inf_le_right a a.2 (congrArg Subtype.val ha)
      fun g hg => congrArg Subtype.val (hi g hg)
    exact ⟨⟨b, hb⟩, Subtype.ext hf, Subtype.ext e⟩
  · obtain ⟨_, m⟩ := StabilizerModules.cl_lift F (StabilizerModules.comp1 F w _ inf_le_right a a.2 (congrArg Subtype.val ha)
      (congrArg Subtype.val hN))
    exact m
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace PolarisedDeformation.GreenbergWilesCohomology

theorem build (h : T.CohomologicallyTrivialModule) : T.Build := by
  intro l Γ H _ _ _ p X J Kx Y T R _ _ _ _ _ _ _ _ _ r Φ κ pr U D y ρ c F d hd1 hd2
  have : Fact l.Prime := ⟨F.prime⟩
  obtain ⟨P⟩ : Nonempty (Sylow l Γ) := inferInstance
  have hker : ∀ z, d z = 0 → ∃ b, Φ b = 0 ∧ z = inJ p D ρ b := AugmentationSequences.ker_d F d hd1 hd2
  have hd0 : ∀ b, Φ b = 0 → d (inJ p D ρ b) = 0 := fun b hb => by rw [hd1, hb, map_zero]
  have heq : (SpU p D ρ U).comap (inJ p D ρ ∘ₗ κ) = U.comap κ := by
    ext x; rw [Submodule.mem_comap, Submodule.mem_comap, LinearMap.comp_apply, AugmentationSequences.inJ_mem_SpU_iff F]
  exact {
    prime := F.prime
    nb := ⟨P, h l Γ H p X J Kx Y T R r Φ κ pr U D y ρ c F P, nbSpU F P⟩
    tfB := fun b hb => AugmentationSequences.tfB F hd1 hd2 b hb
    tfC := fun z hz => AugmentationSequences.tfC F z hz
    fg := AugmentationSequences.fgQ F hd1 hd2
    inj := (AugmentationSequences.inJ_injective F).comp F.inj
    ker := fun a => by
      change d (inJ p D ρ (κ a)) = 0
      rw [hd1, F.ker, map_zero]
    div := fun z hz => by
      obtain ⟨b, hb, rfl⟩ := hker z hz
      obtain ⟨a, b', hb', rfl⟩ := F.div b hb
      exact ⟨a, inJ p D ρ b', hd0 b' hb', by rw [map_add, map_nsmul]; rfl⟩
    tf := fun z a hz hl => by
      obtain ⟨b, hb, rfl⟩ := hker z hz
      have e : l • b = κ a := AugmentationSequences.inJ_injective F (by rw [map_nsmul]; exact hl)
      obtain ⟨a', rfl⟩ := F.tf b a hb e
      exact ⟨a', rfl⟩
    divE := fun z hzU hz => by
      obtain ⟨b, hb, rfl⟩ := hker z hz
      obtain ⟨a, b', hb'U, hb', rfl⟩ := F.divE b ((AugmentationSequences.inJ_mem_SpU_iff F b).1 hzU) hb
      exact ⟨a, inJ p D ρ b', (AugmentationSequences.inJ_mem_SpU_iff F b').2 hb'U, hd0 b' hb', by rw [map_add, map_nsmul]; rfl⟩
    fgE := by
      have := F.fgE
      exact Module.Finite.equiv (LinearEquiv.ofEq _ _ heq).symm
    euler := fun h hh => AugmentationSequences.eulerB F hd1 hd2 hh }
end PolarisedDeformation.GreenbergWilesCohomology
end
end
section

namespace PolarisedDeformation.GreenbergWilesCohomology
theorem formAll : T.FormAll := fun _ E O =>
  { prime := E.prime
    surj := E.p_surj
    eqv := f_eqv E O
    r_surj := f_r_surj E O
    Φ_surj := f_Φ_surj E O
    projectionSmul₂ := smul_idele_pr E O
    pr_idem := idele_pr_idem E O
    projectionOrthogonal₂ := idele_pr_pr_of_ne E O
    sep := f_sep E O
    projection_on_subgroup := idele_pr_mem_U E O
    glue := f_glue E O
    full := f_full E O
    y_inj := f_y_inj E O
    stab := f_stab E O
    ρ_eqv := f_ρ_eqv E O
    ρ_range := f_ρ_range E O
    ρ_Φ := f_ρ_Φ E O
    unr := f_unr E O
    locS := exists_isTransferImage_of_local_invariant₂ E O
    locI := mem_closure_of_local_isTransferImage_zero E O
    globalRecSurjective := f_globalRecSurjective E O
    globalRecInjective := f_globalRecInjective E O
    c_sq := f_c_sq E O
    c_ne := f_c_ne E O
    ind := f_ind E O
    tfU := mem_U_of_nsmul_mem E O
    fin := f_fin E O
    inj := f_inj E O
    ker := f_ker E O
    div := f_div E O
    tf := mem_range_kappa_of_nsmul_eq E O
    divE := exists_eq_kappa_add_smul_of_mem E O
    fgE := module_finite_sUnits_groupRing E O
    euler := f_euler E O (f_stab E O) (f_y_inj E O) }
theorem algebraicDualityBound_greenbergWiles : T.AlgebraicGreenbergWilesBound := algebraicDualityBound_of_nakayamaRim_cartan_euler₂ pDker cartan euler
theorem algOb' : T.AlgebraicObstructionBound := algOb pDker cartan euler
end PolarisedDeformation.GreenbergWilesCohomology
end
