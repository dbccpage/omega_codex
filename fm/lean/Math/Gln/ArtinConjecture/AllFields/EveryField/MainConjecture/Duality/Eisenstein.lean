import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Duality.Boundary
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Duality.Eigenvalue
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Stage
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Theta.Value
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter
open Gal (frob wildLev Wild GPt)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
open ArtinAllFields.Cx (Af Pl IsClassFn IsLev IsChar wild)
open Sh (Oper)
variable {p n a a' : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {T : F.Lev} {𝔫 : Sh.Num F} {A R : Type} [CommRing A] [Algebra ℤ_[p] A] [Algebra (Witt p) A]
  [CommRing R] [Algebra ℤ_[p] R] {V : Set (Pl 𝔫.K)} {U : OpenSubgroup T.LevelClassGroup} {𝔷 : OperatorMeasure 𝔫} {φ : A →+* R}

theorem push_dual (lev : IsLev p V) (nil : IsNilpotent (p : A)) (c) : (𝔷.dual.op A n V c).push φ V = ((𝔷.op A n V c).push φ V).flip :=
  Oper.push_flip _ lev nil φ lev le_rfl

theorem combs_dual (lev : IsLev p V) (nil : IsNilpotent (p : A)) (n) : combs V U 𝔷.dual φ n = (combs V U 𝔷 φ n).map (Oper.flip.toLinearMap.prodMap .id) := by
  simp only [combs, Submodule.map_span, ← Set.range_comp, push_dual lev nil]; rfl

theorem BdIs.dual {b} {δ : Fin (a + 1 + (a' + 1)) → (Af 𝔫.K)ˣ →* Rˣ} {u} (c : IsChar p V δ) (nil : IsNilpotent (p : A))
    (h : BdIs V U 𝔷 φ b (OperatorDuality.swap δ) (OperatorDuality.swap δ ∘ Fin.castAdd _) (OperatorDuality.swap δ ∘ Fin.natAdd _) u) : BdIs V U 𝔷.dual φ b δ (δ ∘ Fin.castAdd _) (δ ∘ Fin.natAdd _) u := by
  rintro ⟨t, m⟩ α β
  obtain ⟨t, k, rfl⟩ := (combs_dual c.lev nil _).le m
  have ex {n n'} (e : n = n') (t : combs V U 𝔷 φ n) : ∃ s : combs V U 𝔷 φ n', HEq t.1.1 s.1.1 ∧ s.1.2 = t.1.2 := by subst e; exact ⟨t, .rfl, rfl⟩
  obtain ⟨s, e, f⟩ := ex (show a + 1 + a' = a' + 1 + a by omega) ⟨t, k⟩
  obtain ⟨len, t₂, t₁, bd, eq⟩ := h s β α
  refine ⟨len, fun i => ⟨((t₁ i).1.1.flip, (t₁ i).1.2), (combs_dual c.lev nil _).ge ⟨_, (t₁ i).2, rfl⟩⟩,
    fun i => ⟨((t₂ i).1.1.flip, (t₂ i).1.2), (combs_dual c.lev nil _).ge ⟨_, (t₂ i).2, rfl⟩⟩, OperatorDuality.hasBdAt c bd e, ?_⟩
  rw [f, mul_right_comm] at eq
  exact eq.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

theorem gen_inv {M M' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] {e : M →ₗ[R] M'} {f : Module.End R M} {g : Module.End R M'}
    (h : ∀ z, g (e (f z)) = e z) {z} (m : z ∈ f.maxGenEigenspace (-1)) : e z ∈ g.maxGenEigenspace (-1) := by
  simp only [Module.End.mem_maxGenEigenspace, neg_smul, one_smul, sub_neg_eq_add] at m ⊢
  have (k : ℕ) : ((g + 1) ^ k) (e z) = (g ^ k) (e (((f + 1) ^ k) z)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, ← Module.End.mul_apply, add_mul, ← pow_succ', pow_succ, pow_succ']
      simp [h, add_comm]
  exact m.imp fun k m => by simp [this, m]

open HomologicalComplex in
theorem IsScalar.dual (lev : IsLev p V) (nil : IsNilpotent (p : R)) {δ : Fin 1 → (Af 𝔫.K)ˣ →* Rˣ} {Z : Oper 1 R 𝔫.X V} {c}
    (h : IsScalar (fun i => (δ i.rev)⁻¹) Z c) : IsScalar δ Z.flip c := fun z m => by
  obtain ⟨f, k⟩ := OperatorDuality.exists_iso (X := 𝔫.X) (δ := δ) lev nil fun _ => rfl
  have k' (T z) := congrArg (fun g => ModuleCat.Hom.hom (R := R) (homologyMap g (0 : ℤ)) z) (k T)
  simp only [homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at k'
  refine (show Function.Injective (homologyMap f.hom 0).hom from (homologyMapIso f 0).toLinearEquiv.injective) ?_
  rw [k', map_smul]
  refine h _ fun v o => gen_inv (fun z => ?_) (m v o)
  have := congrArg (·.1 (OperatorDuality.ord 𝔫.X V δ)) ((Oper.flip_hecke (X := 𝔫.X) lev nil v (le_refl 1)).trans (OperatorDuality.hecke_zero lev o))
  have inv {Y : ArtinAllFields.OperatorCalculus.Cx R} {f g : Y ⟶ Y} (e : CategoryTheory.CategoryStruct.comp f g = CategoryTheory.CategoryStruct.id Y) (z) :
      (homologyMap g 0).hom ((homologyMap f 0).hom z) = z := by rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← homologyMap_comp, e, homologyMap_id]; rfl
  rw [← k', inv]
  rw [Oper.on, Oper.on, dif_pos (OperatorDuality.ord 𝔫.X V δ).supp, dif_pos (OperatorDuality.ord 𝔫.X V δ).supp]; exact this

variable (W : Type) [CommRing W] [IsCNL W] [Algebra (Witt p) W] {θ₁ : Sys F W}

variable (𝔷 a a') in
def HasFace : Prop := ∀ b, ∃ κ : ℤˣ → 𝔸 W (wildLev F).H, (∀ e, IsUnit (κ e)) ∧ ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] [Algebra (Witt p) A], IsNilpotent (p : A) → ∃ e,
  ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] (φ : A →+* R) V T, Mod 𝔷.X T → V ⊆ 𝔫.lev T 0 → ∀ (U : OpenSubgroup T.LevelClassGroup) (δ : Fin (a + 1 + (a' + 1)) → (Af 𝔫.K)ˣ →* Rˣ), IsChar p V δ →
  ∃ u, BdIs V U 𝔷 φ b δ (δ ∘ Fin.castAdd _) (δ ∘ Fin.natAdd _) u ∧
    ∀ (C : Type) [CommRing C] [IsCNL C] [IsArtinianRing C] [PComplete p C] (f : W →+* C) [IsLocalHom f] (z : R →+* C),
      (∀ w : Witt p, z (φ (algebraMap _ _ w)) = f (algebraMap _ _ w)) → (∀ k x, z (δ k (ArtinAllFields.Cx.part (wild p 𝔫.K) x)).1 = 1) → Reads z u (glob (wildLev F) T (measureRingMap f (κ e)))

variable {W}

theorem Extends.inv {C : Type} [CommRing C] [IsCNL C] {z : R →+* C} {δ : (Af 𝔫.K)ˣ →* Rˣ} {χ : T.LevelClassGroup →* Cˣ} (h : Extends V z δ χ) : Extends V z δ⁻¹ χ⁻¹ :=
  ⟨fun g => by rw [MonoidHom.inv_apply, ← map_inv]; exact h.1 _, Th.cls_comp h.2 (·⁻¹),
    fun a => congrArg (fun u : Cˣ => u⁻¹.1) (Units.ext (u := Units.map z.toMonoidHom (δ _)) (h.3 a))⟩

theorem Eis.dual (h : Eis 𝔷 θ₁) (face : ∀ n, HasFace 0 n 𝔷 W) : Eis 𝔷.dual θ₁ true where
  hecke A _ _ _ nil V c lev m le v := OperatorDuality.flip_central lev nil fun k _ => h.hecke A nil V c lev m le v k
  one A R _ _ _ _ _ V T nil st φ md le fu U δ c sm := by
    obtain ⟨m, s, r⟩ := h.one A R V T nil st φ md le fu U (OperatorDuality.isChar_inv c Fin.rev) fun a => by rw [MonoidHom.inv_apply, ← map_inv]; exact sm _
    exact ⟨m, fun g k => by rw [push_dual c.lev nil]; exact (s g k).dual c.lev c.nil, fun C _ _ _ _ f _ z χ w e => r C f z χ⁻¹ w e.inv⟩
  face n b := (face n b).imp fun κ => .imp_right fun h A _ _ _ nil => (h A nil).imp fun e h R _ _ φ V T md le U δ c => by
    obtain ⟨u, bd, r⟩ := h R φ V T md le U (OperatorDuality.swap (n := n + 1) (n' := 1) δ) (OperatorDuality.isChar_inv c _)
    refine ⟨u, ?_, fun C _ _ _ _ f _ z w o => r C f z w fun k x => by rw [OperatorDuality.swap, MonoidHom.inv_apply, ← map_inv, ← map_inv, o]⟩
    rw [show (fun _ : Fin (0 + 1) => δ (.last _)) = δ ∘ Fin.natAdd (n + 1) from funext fun i => congrArg δ (Fin.ext (by simp))]
    exact bd.dual c nil

end ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation
