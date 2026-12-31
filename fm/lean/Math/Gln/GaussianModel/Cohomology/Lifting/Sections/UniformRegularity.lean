import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.ClosedSubscheme
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.GoodDegrees

namespace GaussianCohomology.Lift.Sections

open RamanujanBound Variety Function CategoryTheory Filter

variable {k : Type} [Field k] {B : Variety k} {t a : B.A} {I : Ideal B.A} {g h : B.G}

variable (t I) in
@[irreducible] def colon : Ideal B.A := Submodule.comap (LinearMap.lsmul B.A B.A t) I

theorem mem_colon : a ∈ colon t I ↔ t * a ∈ I := by rw [colon]; rfl

theorem colon_one : colon 1 I = I := Ideal.ext (by simp [mem_colon])

theorem colon_sup (i m : ℕ) : colon t (.span {t ^ (i + 1)} ⊔ colon (t ^ m) I) = .span {t ^ i} ⊔ colon (t ^ (m + 1)) I := by
  ext a
  simp only [mem_colon, Ideal.mem_span_singleton_sup, ← eq_sub_iff_add_eq', exists_eq_right]
  exact exists_congr fun b => by congr! 1; ring

variable (I g) in
def GoodMod : Prop := ∃ _ : B.Homog I, (B.O.quot I).Good g

variable (mem : t ∈ B.deg 0)

include mem

theorem homog_colon [B.Homog I] : B.Homog (colon t I) := .of_mod <| B.O.homog_of_proj fun g a h =>
  mem_colon.2 (Set.mem_of_eq_of_mem (s := (I : Set B.A)) (B.O.proj_add_smul mem g a).symm (B.O.proj_mem_of_mem (S := I) (mem_colon.1 h) _))

theorem GoodMod.of_colon [B.Homog I] {J K : Ideal B.A} (u : ∀ a, a ∈ J ↔ t * a ∈ I) (v : K = .span {t} ⊔ I) : GoodMod J g → GoodMod K g → GoodMod I g := by
  rintro ⟨_, p⟩ ⟨_, q⟩
  let i : B.O.quot J ⟶ B.O.quot I := Mod.quotMap (Mod.ofHom B.O B.O (LinearMap.lsmul B.A B.A t) fun _ _ m => B.mul_mem mem m (zero_add _)) J I fun a => (u a).1
  let j : B.O.quot I ⟶ B.O.quot K := Mod.quotMap (𝟙 B.O) I K (le_sup_right.trans v.ge)
  refine ⟨‹_›, Mod.good₂ (f := i) (g := j) ((injective_iff_map_eq_zero _).2 (J.mkQ_surjective.forall.2 fun a z => ?_))
    (I.mkQ_surjective.forall.2 fun a => ?_) (K.mkQ_surjective.forall.2 fun a => ⟨I.mkQ a, rfl⟩) p q⟩
  · exact (Submodule.Quotient.mk_eq_zero J).2 ((u a).2 ((Submodule.Quotient.mk_eq_zero I).1 z))
  refine (Submodule.Quotient.mk_eq_zero K (x := a)).trans (.trans ?_ J.mkQ_surjective.exists.symm)
  simp only [v, Ideal.mem_span_singleton_sup, ← eq_sub_iff_add_eq', exists_eq_right, mul_comm _ t]
  exact exists_congr fun b => (Submodule.Quotient.eq I).symm.trans eq_comm

theorem GoodMod.ker [B.Homog I] : GoodMod I g → GoodMod (colon t I) g → (Mod.ker ((B.cut I).O.mul ⟨0, _, (B.cutMap I).map_mem mem⟩)).Good g := by
  rintro ⟨_, p⟩ ⟨_, q⟩
  let τ := (B.O.quot I).mul ⟨0, t, mem⟩
  let j : B.O.quot I ⟶ B.O.quot (colon t I) := Mod.quotMap (𝟙 B.O) I (colon t I) fun _ m => mem_colon.2 (I.mul_mem_left t m)
  exact ((B.tight_cut I _).same (M := Mod.ker τ) (N := Mod.ker ((B.cut I).O.mul ⟨0, _, (B.cutMap I).map_mem mem⟩)) injective_id
    ⟨⟨fun a => ⟨a.1, a.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩ bijective_id fun _ _ => id).good.2 <|
      Mod.good₁ (f := (B.O.quot I).incl τ.hom.ker) (g := j) Subtype.val_injective (I.mkQ_surjective.forall.2 fun a =>
        ((Submodule.Quotient.mk_eq_zero (colon t I)).trans (mem_colon.trans (Submodule.Quotient.mk_eq_zero I).symm)).trans (τ.hom.exact_subtype_ker_map (I.mkQ a)))
        ((colon t I).mkQ_surjective.forall.2 fun a => ⟨I.mkQ a, rfl⟩) p q

theorem eventually_goodMod [IsNoetherianRing B.A] (J : Ideal B.A) [B.Homog J] (H : ∀ (I : Ideal B.A) [B.Homog I], t ∈ I → ∀ᶠ n : ℕ in atTop, GoodMod I (n • h)) :
    ∀ᶠ n : ℕ in atTop, ∀ i m : ℕ, GoodMod (.span {t ^ i} ⊔ colon (t ^ m) J) (n • h) := by
  have pow (m : ℕ) : t ^ m ∈ B.deg 0 := by simpa using SetLike.pow_mem_graded m mem
  have (m : ℕ) : B.Homog (colon (t ^ m) J) := homog_colon (pow m)
  have (m : ℕ) : B.Homog (.span {t ^ m}) := ⟨Ideal.homogeneous_span _ _ (forall_eq.2 ⟨0, pow m⟩)⟩
  obtain ⟨l, e⟩ := monotone_stabilizes_iff_noetherian.2 ‹IsNoetherianRing B.A›
    ⟨fun m => colon (t ^ m) J, monotone_nat_of_le_succ fun m a h => mem_colon.2 (by rw [pow_succ', mul_assoc]; exact J.mul_mem_left t (mem_colon.1 h))⟩
  filter_upwards [(Finset.Iic l).eventually_all.2 fun m _ => H (.span {t ^ 1} ⊔ colon (t ^ m) J) (Ideal.mem_sup_left (Ideal.subset_span (by simp)))] with n good i
  induction i with
  | zero =>
    simp only [pow_zero, Ideal.span_singleton_one, top_sup_eq]
    exact fun _ => ⟨inferInstance, (Mod.good_of_null .of_subsingleton).2 (Subsingleton.elim ..)⟩
  | succ i ih =>
    refine fun m => .of_colon mem (fun _ => by rw [← colon_sup, mem_colon]) rfl (ih (m + 1)) ?_
    rw [← sup_assoc, sup_eq_left.2 (Ideal.span_singleton_le_span_singleton.2 (dvd_pow_self t i.succ_ne_zero))]
    obtain le | le := le_total m l
    · simpa using good m (by simpa)
    · simpa [show colon _ J = colon _ J from e m le] using good l (by simp)

end GaussianCohomology.Lift.Sections
