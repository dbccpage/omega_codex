import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Theta.Defs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OperatorPushforward
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ZetaOperator
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter
open Gal (wildLev)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
open ArtinAllFields.Cx (Af Pl IsClassFn IsLev IsChar wild)
open Sh (Oper)
variable {p n : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {𝔫 : Sh.Num F} {B : L.Base p} {𝔨 : GlobalChoices₂ B}
  {A R C : Type} [CommRing A] [Algebra ℤ_[p] A] [Algebra (Witt p) A] [CommRing R] [Algebra ℤ_[p] R] [CommRing C] {V : Set (Pl 𝔫.K)} {U : OpenSubgroup T.LevelClassGroup}

section
variable (𝔷 : OperatorMeasure 𝔫) (φ : A →+* R) (V U)

def combs (n : ℕ) : Submodule R (Oper (n + 1) R 𝔫.X V × (FiniteClassGroupRing R U → R)) := .span R (.range fun x : T.LevelClassGroup × ℤ => ((𝔷.op A n V ⟨T, U, x.1, x.2⟩).push φ V, (cf · x.1 x.2)))

def BdIs {a a' : ℕ} (b : Bool) (δ : Fin (a + 1 + (a' + 1)) → (Af 𝔫.K)ˣ →* Rˣ) (δ₁ : Fin (a + 1) → (Af 𝔫.K)ˣ →* Rˣ) (δ₂ : Fin (a' + 1) → (Af 𝔫.K)ˣ →* Rˣ) (u : FiniteClassGroupRing R U) : Prop :=
  ∀ (t : combs V U 𝔷 φ (a + 1 + a')) α β, ∃ (len : ℕ) (t₁ : ℕ → combs V U 𝔷 φ a) (t₂ : ℕ → combs V U 𝔷 φ a'),
    Oper.HasBdAt (n := a + 1) (n' := a' + 1) b δ δ₁ δ₂ t.1.1 len (fun k => (t₁ k).1.1) (fun k => (t₂ k).1.1) ∧ t.1.2 (u * α * β) = ∑ k ∈ .range len, (t₁ k).1.2 α * (t₂ k).1.2 β
end

variable {W : Type} [CommRing W] [IsCNL W] [Algebra (Witt p) W] {𝔷 : OperatorMeasure 𝔫} {θ₁ : Sys F W}

structure Eis (𝔷 : OperatorMeasure 𝔫) (θ₁ : Sys F W) (du : Bool := false) : Prop where
  hecke : ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] [Algebra (Witt p) A], IsNilpotent (p : A) → ∀ V (c : ThetaCoefficientIndex F), IsLev p V → Mod 𝔷.X c.S → V ⊆ 𝔫.lev c.S 0 →
    ∀ v k, (𝔷.op A 0 V c * Sh.Oper.hecke _ _ v k - Sh.Oper.hecke _ _ v k * 𝔷.op A 0 V c).Null
  one : ∀ (A R : Type) [CommRing A] [Algebra ℤ_[p] A] [Algebra (Witt p) A] [CommRing R] [Algebra ℤ_[p] R] V T, IsNilpotent (p : A) → Sh.IsSt p R → ∀ φ : A →+* R,
    Mod 𝔷.X T → V ⊆ 𝔫.lev T 0 → Full V → ∀ (U : OpenSubgroup T.LevelClassGroup) {δ : Fin 1 → (Af 𝔫.K)ˣ →* Rˣ}, IsChar p V δ → (∀ a, IsNilpotent ((δ 0 a).1 - 1)) →
    ∃ m : FiniteClassGroupRing R U, (∀ g k, IsScalar δ ((𝔷.op A 0 V ⟨T, U, g, k⟩).push φ V) (cf m g k)) ∧
      ∀ (C : Type) [CommRing C] [IsCNL C] [IsArtinianRing C] [PComplete p C] (f : W →+* C) [IsLocalHom f] (z : R →+* C) (χ : T.LevelClassGroup →* Cˣ),
        (∀ w : Witt p, z (φ (algebraMap _ _ w)) = f (algebraMap _ _ w)) → Extends V z (δ 0) χ → Reads z m (tw (cond du χ⁻¹ χ) (measureRingMap f (θ₁ T)))
  face : ∀ (n : ℕ) b, ∃ κ : ℤˣ → 𝔸 W (wildLev F).H, (∀ e, IsUnit (κ e)) ∧ ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A] [Algebra (Witt p) A], IsNilpotent (p : A) → ∃ e,
    ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R] (φ : A →+* R) V T, Mod 𝔷.X T → V ⊆ 𝔫.lev T 0 → ∀ (U : OpenSubgroup T.LevelClassGroup) (δ : Fin (n + 1 + 1) → (Af 𝔫.K)ˣ →* Rˣ), IsChar p V δ →
    ∃ u, BdIs V U 𝔷 φ (a := n) (a' := 0) b δ (δ ∘ Fin.castSucc) (fun _ => δ (.last _)) u ∧
      ∀ (C : Type) [CommRing C] [IsCNL C] [IsArtinianRing C] [PComplete p C] (f : W →+* C) [IsLocalHom f] (z : R →+* C),
        (∀ w : Witt p, z (φ (algebraMap _ _ w)) = f (algebraMap _ _ w)) → (∀ k x, z (δ k (ArtinAllFields.Cx.part (wild p 𝔫.K) x)).1 = 1) → Reads z u (glob (wildLev F) T (measureRingMap f (κ e)))

theorem homology_smul {Y : ArtinAllFields.OperatorCalculus.Cx R} (r : R) (f : Y ⟶ Y) : HomologicalComplex.homologyMap (r • f) 0 = r • HomologicalComplex.homologyMap f 0 :=
  CategoryTheory.ShortComplex.homologyMap_smul ((HomologicalComplex.shortComplexFunctor _ _ 0).map f) r

theorem isScalar_combs {φ : A →+* R} {δ} {m : FiniteClassGroupRing R U} (h : ∀ g k, IsScalar δ ((𝔷.op A 0 V ⟨T, U, g, k⟩).push φ V) (cf m g k)) (t : combs V U 𝔷 φ 0) : IsScalar δ t.1.1 (t.1.2 m) := by
  intro z hz
  have e (Z : Oper 1 R 𝔫.X V) : Z.on (𝔫.X.principalSeriesAt R V δ) ∅ = Z.1 ⟨R, _, ∅, fun _ h => h.elim⟩ := dif_pos _
  have l : IsLinearMap R fun Z : Oper 1 R 𝔫.X V => Z.on (𝔫.X.principalSeriesAt R V δ) ∅ := by simp only [e]; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨t, mem⟩ := t
  dsimp only
  induction mem using Submodule.span_induction with
  | mem _ m => obtain ⟨x, rfl⟩ := m; exact h _ _ z hz
  | zero => simp [l.map_zero]
  | add _ _ _ _ a b => simp [l.map_add, add_smul, ← a, ← b]
  | smul _ _ _ a => simp [l.map_smul, homology_smul, mul_smul, ← a]

theorem Eis.comm {du} (h : Eis 𝔷 θ₁ du) (nil : IsNilpotent (p : A)) {φ : A →+* R} (lev : IsLev p V) (md : Mod 𝔷.X T) (le : V ⊆ 𝔫.lev T 0) (t : combs V U 𝔷 φ 0) (v k) :
    (t.1.1 * Sh.Oper.hecke _ _ v k - Sh.Oper.hecke _ _ v k * t.1.1).Null := by
  by_cases hv : v ∈ V; · simp [Sh.Oper.hecke, hv, Sh.Oper.null_zero]
  obtain ⟨t, mem⟩ := t
  dsimp only
  induction mem using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨x, rfl⟩ := m
    have : (Sh.Oper.pushHom φ le_rfl _).Null := Sh.Oper.push_null φ le_rfl _ (h.hecke A nil V ⟨T, U, x.1, x.2⟩ lev md le v k)
    rw [map_sub, map_mul, map_mul] at this
    rw [← Sh.Oper.push_hecke φ le_rfl lev lev v hv]; exact this
  | zero => simp [Sh.Oper.null_zero]
  | add _ _ _ _ a b => rw [Prod.fst_add, add_mul, mul_add, add_sub_add_comm]; exact a.add b
  | smul r _ _ a => simpa [smul_sub] using a.sandwich (r • 1) 1

theorem Eis.value {du} (h : Eis 𝔷 θ₁ du) {A R : ℕ → Type} [∀ j, CommRing (A j)] [∀ j, Algebra ℤ_[p] (A j)] [∀ j, Algebra (Witt p) (A j)] [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
    (nil : ∀ j, IsNilpotent (p : A j)) (st : ∀ j, Sh.IsSt p (R j)) (φ : ∀ j, A j →+* R j) (n : ℕ) (e : List Bool) (y : Sh.Datum (n + 1) (Sh.StageRingProduct R) S)
    (ch : ∀ i : StageIndex₂, IsChar p (𝔫.lev S i.2) (𝔫.stageCharacter₂ y i)) (sm : ∀ i k a, IsNilpotent ((𝔫.stageCharacter₂ y i k a).1 - 1)) :
    ∃ κ : 𝔸 W (wildLev F).H, IsUnit κ ∧ ∀ (T : StageIndex₂ → F.Lev) (U : ∀ i, OpenSubgroup (T i).LevelClassGroup), (∀ᶠ i : StageIndex₂ in StageUltrafilter₃, (Mod 𝔷.X (T i) ∧ 𝔫.lev S i.2 ⊆ 𝔫.lev (T i) 0) ∧ Full (𝔫.lev S i.2)) →
    ∃ m : ∀ i : StageIndex₂, FiniteClassGroupRing (R i.1) (U i),
      (∀ (t : ∀ i : StageIndex₂, combs (𝔫.lev S i.2) (U i) 𝔷 (φ i.1) n) (s : Sh.StageRingProduct R), (∀ᶠ i in StageUltrafilter₃, s i = (t i).1.2 (m i)) → HasValue 𝔫 s n e y fun i => (t i).1.1) ∧
      ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, ∀ (C : Type) [CommRing C] [IsCNL C] [IsArtinianRing C] [PComplete p C] (f : W →+* C) [IsLocalHom f] (z : R i.1 →+* C) (χ : Fin (n + 1) → (T i).LevelClassGroup →* Cˣ),
        (∀ w : Witt p, z (φ _ (algebraMap _ _ w)) = f (algebraMap _ _ w)) → (∀ k, Extends (𝔫.lev S i.2) z (𝔫.stageCharacter₂ y i k) (χ k)) →
        (∀ k x, z (𝔫.stageCharacter₂ y i k (ArtinAllFields.Cx.part (wild p 𝔫.K) x)).1 = 1) → Reads z (m i) (glob (wildLev F) (T i) (measureRingMap f κ) * ∏ k, tw (cond du (χ k)⁻¹ (χ k)) (measureRingMap f (θ₁ (T i)))) := by
  induction n generalizing e with
  | zero =>
    refine ⟨1, isUnit_one, fun T U ok => ?_⟩
    obtain ⟨m, H⟩ := Filter.skolem.1 (ok.mono fun i o => h.one _ _ _ _ (nil i.1) (st i.1) (φ i.1) o.1.1 o.1.2 o.2 (U i) (ch i) (sm i 0))
    refine ⟨m, fun t s eq => ⟨fun v k => ok.mono fun i o => h.comm (nil _) (ch i).lev o.1.1 o.1.2 (t i) v k, ?_⟩, H.mono fun i H C _ _ _ _ f _ z χ w ex _ => ?_⟩
    · filter_upwards [eq, H] with i eq H
      rw [eq]; exact isScalar_combs H.1 (t i)
    · rw [map_one, map_one, one_mul, Fin.prod_univ_one]; exact H.2 C f z _ w (ex 0)
  | succ n ih =>
    obtain ⟨κ, un, ih⟩ := ih e.tail (MainConjecturePropagation.sub y Fin.castSucc) (fun i => ⟨(ch i).1, (ch i).2, fun k => (ch i).3 k.castSucc⟩) fun i k => sm i k.castSucc
    obtain ⟨κ', un', fa⟩ := h.face n e.headI
    obtain ⟨ε, fa⟩ := StageUltrafilter₃.eventually_exists_iff.1 (.of_forall fun i : StageIndex₂ => fa _ (nil i.1))
    refine ⟨κ' ε * κ, (un' ε).mul un, fun T U ok => ?_⟩
    obtain ⟨α, val, rd⟩ := ih T U ok
    obtain ⟨β, H⟩ := Filter.skolem.1 (ok.mono fun i o => h.one _ _ _ _ (nil i.1) (st i.1) (φ i.1) o.1.1 o.1.2 o.2 (U i) (δ := fun _ => 𝔫.stageCharacter₂ y i (.last _))
      ⟨(ch i).1, (ch i).2, fun _ => (ch i).3 _⟩ (sm i _))
    obtain ⟨u, K⟩ := Filter.skolem.1 ((ok.and fa).mono fun i o => o.2 _ (φ i.1) _ _ o.1.1.1 o.1.1.2 (U i) _ (ch i))
    refine ⟨fun i => u i * α i * β i, fun t s eq => ?_, ?_⟩
    · obtain ⟨len, bd⟩ := Filter.skolem.1 (K.mono fun i K => K.1 (t i) (α i) (β i))
      obtain ⟨t₁, bd⟩ := Filter.skolem.1 bd
      obtain ⟨t₂, bd⟩ := Filter.skolem.1 bd
      refine ⟨_, ?_, val (fun i => ∑ a ∈ .range (len i), (t₂ i a).1.2 (β i) • t₁ i a) s ?_⟩
      · refine ⟨⟨len, fun a i => (t₁ i a).1.1, fun a i => (t₂ i a).1.1⟩, fun a i => (t₂ i a).1.2 (β i), bd.mono fun _ b => b.1,
          fun a v k => ok.mono fun i o => h.comm (nil _) (ch i).lev o.1.1 o.1.2 (t₂ i (a i)) v k, H.mono fun i H => ⟨?_, fun a => isScalar_combs H.1 _⟩⟩
        simp only [Submodule.coe_sum, Prod.fst_sum]; rfl
      · filter_upwards [eq, bd] with i eq bd
        rw [eq, bd.2, Submodule.coe_sum, Prod.snd_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun _ _ => mul_comm ..
    · filter_upwards [rd, H, K] with i rd H K C _ _ _ _ f _ z χ w ex one
      rw [map_mul, map_mul, Fin.prod_univ_castSucc]
      simpa only [mul_assoc] using ((K.2 C f z w one).mul (rd C f z _ w (fun k => ex k.castSucc) fun k => one k.castSucc)).mul (H.2 C f z _ w (ex (.last _)))

end ArtinAllFields.EF.MC.MainConjecturePropagation.ThetaPropagation
