import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.ArtinFormalism.Main
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Comparison
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Multivectors.Multivector
open Filter Topology
open Fam hiding Generic decompositionEmbedding₂ twist
open Blk (H twist Off Conj ofChar Weil gal weil recip)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {W : Basic} {L L₁ : LimitField p} [B.Over L.toSubgroup] [B.Over L₁.toSubgroup] {V : Values B W}
  {S S₁ T T₁ : Set (Place p)} [Fact (IsLevel L.toSubgroup S)] [Fact (IsLevel L₁.toSubgroup S₁)] {Λ Λ₁ C A I : Type} [Fintype I] {a : 𝔾 p}
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ]
  [CommRing Λ₁] [IsLocalRing Λ₁] [IsNoetherianRing Λ₁] [PComplete p Λ₁] [IsAdicComplete (IsLocalRing.maximalIdeal Λ₁) Λ₁]
  [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra C A]
  [IsAlgClosed C] [FiniteDimensional C A] [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsScalarTower (PadicAlgCl p) C A]
  {X : Forms B W L Λ} {X₁ : Forms B W L₁ Λ₁} {𝔏 𝔏₁ : Locals p} {ι : Λ →+* A} {ι₁ : Λ₁ →+* A} {ν₁ : Ch L₁}
  {η : Blocks W.N A fun v : B.PrimesAboveP L => v.K} {η₁ : Blocks W.N A fun w : B.PrimesAboveP L₁ => w.K}

section
variable {ν : I → Ch L} (Z : ∀ k, Multivector C V 𝔏 X (ν k) ι η) (Z₁ : Multivector C V 𝔏₁ X₁ ν₁ ι₁ η₁) {ξ : I → Chars (Cl L.toSubgroup S) C}

theorem cross_artin [IsIso B] [Fact (IsLevel L₁.toSubgroup S)] [Fact (IsLevel L.toSubgroup T)] [Fact (IsLevel L₁.toSubgroup T)] {Λ' : Type}
    [CommRing Λ'] [IsLocalRing Λ'] [IsNoetherianRing Λ'] [PComplete p Λ'] [IsAdicComplete (IsLocalRing.maximalIdeal Λ') Λ']
    (f : Λ →+* Λ') [IsLocalHom f] {κ : Λ' →+* A} (pt : IsPoint κ) (hV : V.IsNormalisedByLocalModel) (le : L₁ ≤ L) (j : Λ₁ →+* Λ) [IsLocalHom j]
    (bc : X.Rel X₁ j fun _ => ArtinSoluble.Z.Form.IsBC) (unr : ∀ k, ArtinSoluble.Z.UnrOut S (ν k)) (hST : S ⊆ T) (has : ∀ k, V.HasΘ X (ν k) S ∧ V.HasΘ X (ν k) T)
    (has₁ : V.HasΘ X₁ ν₁ S ∧ V.HasΘ X₁ ν₁ T) (prim : ∀ k t, (V.Θ X (ν k) T t).Primitive) (inj : Function.Injective fun k => whole (ν k) (ξ k))
    (card : Fintype.card I = L₁.toSubgroup.relIndex L) (res : ∀ k (g : L₁.toSubgroup), whole (ν k) (ξ k) ⟨g, le g.2⟩ = algebraMap ℂ_[p] C (ν₁ g))
    (mu : ∀ k g (c : ℂ_[p]), algebraMap ℂ_[p] C c = ξ k g → ∃ r, κ (f r) = algebraMap ℂ_[p] A c ∧ ∀ x ∈ X.pts, x r = algebraMap ℂ_[p] _ c)
    (ov : ∀ k, ((edge B L S).spec f (V.Θ X (ν k) S true)).IsOver) (ov₁ : ((edge B L₁ S).spec (f.comp j) (V.Θ X₁ ν₁ S true)).IsOver) :
    (∀ t, (down B le (subset_refl T) j (V.Θ X₁ ν₁ T t)).Primitive) ∧
      Cross (edge B L S) (fun χ => ∏ k, (edge B L S).val κ ((edge B L S).spec f (V.Θ X (ν k) S true)) (χ * ξ k))
        fun χ => (edge B L₁ S).val κ ((edge B L₁ S).spec (f.comp j) (V.Θ X₁ ν₁ S true)) (χ.comp (Cl.map le (subset_refl S))) := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  have hL : ∀ g ∈ L₁.toSubgroup, 1 * g * 1⁻¹ ∈ L.toSubgroup := fun g h => by rw [inv_one, one_mul, mul_one]; exact le h
  have res' (k) (g : L₁.toSubgroup) : whole (ν k) (ξ k) ⟨_, hL g g.2⟩ = algebraMap ℂ_[p] C (ν₁ g) := by simpa using res k g
  have card' : Fintype.card I * L.toSubgroup.index = L₁.toSubgroup.index := card ▸ Subgroup.relIndex_mul_index le
  obtain ⟨k₀⟩ : Nonempty I := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero (left_ne_zero_of_mul (card' ▸ Subgroup.FiniteIndex.index_ne_zero)))
  choose ξ₀ fin hξ using fun k => Chars.exists_map_eq_of_finOrder (algebraMap ℂ_[p] C) (norm_algebraMap' C)
    (fin_of_res hL (has k).1.fix.fin has₁.1.fix.fin (res' k))
  have eξ (k g) : algebraMap ℂ_[p] C (ξ₀ k g) = ξ k g := by rw [← hξ]; rfl
  have ext {r r' : Λ} (h : ∀ x ∈ X.pts, x r = x r') : r = r' := sub_eq_zero.1 (X.dense _ fun x m => by rw [map_sub, h x m, sub_self])
  have this (k) : ∃ r : Cl L.toSubgroup S →* Λˣ, (∀ g, (r g : Λ) - 1 ∈ IsLocalRing.maximalIdeal Λ) ∧ (∀ g, κ (f (r g)) = algebraMap C A (ξ k g)) ∧
      ∀ x ∈ X.pts, ∀ g, x (r g) = algebraMap ℂ_[p] _ (ξ₀ k g) := by
    choose r hι hx using fun g => mu k g _ (eξ k g)
    refine ⟨MonoidHom.toHomUnits ⟨⟨r, ext fun x m => by simp [hx _ x m]⟩, fun _ _ => ext fun x m => by simp [hx _ x m]⟩, fun g => ?_,
      fun g => (hι g).trans (by rw [← eξ, ← IsScalarTower.algebraMap_apply]), fun x m g => hx g x m⟩
    obtain ⟨n, e⟩ := (Chars.isOfFinOrder_iff (p := p)).1 (fin k)
    have one : r g ^ p ^ n = 1 := ext fun x m => by
      simpa [hx _ x m] using congrArg (fun χ : Chars _ ℂ_[p] => algebraMap ℂ_[p] (Ultra ℂ_[p]) (χ g)) e
    have : CharP (IsLocalRing.ResidueField Λ) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
      rw [← map_natCast (IsLocalRing.residue Λ), IsLocalRing.residue_eq_zero_iff]; exact PComplete.mem_maximalIdeal p Λ)
    refine (IsLocalRing.residue_eq_zero_iff (r g - 1)).1 (eq_zero_of_pow_eq_zero (n := p ^ n) ?_)
    rw [map_sub, sub_pow_char_pow, ← map_pow, one]; simp
  choose r hr hι hx using this
  let τ (k) := tw (ν k) (ξ₀ k)
  have eτ (k g) : τ k g = ν k g * ξ₀ k (toCl _ S g) := rfl
  have wτ (k g) : algebraMap ℂ_[p] C (τ k g) = whole (ν k) (ξ k) g := by rw [eτ, whole, ← eξ]; simp
  have rτ (k) : Ch.res (τ k) le = ν₁ := ContinuousMonoidHom.ext fun g => Units.ext <| (algebraMap ℂ_[p] C).injective ((wτ k _).trans (res k g))
  have hμ {T} (h : S ⊆ T) (k) : Ch.res (τ k / τ k₀) le = 1 ∧ ArtinSoluble.Z.UnrOut T ⇑(τ k / τ k₀) :=
    ⟨show Ch.res (τ k) le / Ch.res (τ k₀) le = 1 by rw [rτ, rτ, div_self'], fun w n g m => by
      have n : w ∉ S := fun m => n (h m)
      change τ k g / τ k₀ g = 1
      simp [eτ, toCl_inertia n m, unr _ w n g m]⟩
  have inj' : Function.Injective fun k => τ k / τ k₀ := fun i j e => inj (funext fun g => by simp only [← wτ, div_left_inj.1 e])
  have hΘ (k) : V.IsΘ X (τ k₀ * (τ k / τ k₀)) S fun t => (edge B L S).twist (r k) (hr k) (V.Θ X (ν k) S t) := by
    rw [mul_div_cancel]; exact Values.IsΘ.twist (has k).1 (r k) (hr k) (fin k) (hx k)
  have this (k) : ∃ F, V.IsΘ X (τ k₀ * (τ k / τ k₀)) T F ∧ ∀ t, (F t).Primitive := by
    let π := Cl.map (le_refl L.toSubgroup) hST
    rw [mul_div_cancel, show τ k = tw (ν k) ((ξ₀ k).comp π) from ContinuousMonoidHom.ext fun g =>
      congrArg (ν k g * ξ₀ k ·) (show toCl _ S g = π (toCl _ T g) by rw [← cl_coe, ← cl_coe, Cl.map_cl _ _ g.2])]
    exact ⟨_, Values.IsΘ.twist (has k).2 ((r k).comp π.toMonoidHom) (fun _ => hr k _) ((Chars.pull π).isOfFinOrder (fin k))
      fun x m _ => hx k x m _, fun t m => prim k t ((Submodule.sub_mem_iff_right _ m).1 (Ideal.le_radical (Edge.twist_sub_mem _ _ _ _)))⟩
  choose F hF pF using this
  have h₁ {T} [Fact (IsLevel L₁.toSubgroup T)] (h : V.HasΘ X₁ ν₁ T) : V.IsΘ X₁ (Ch.res (τ k₀) le) T (V.Θ X₁ ν₁ T) := by rwa [rτ]
  obtain ⟨b, -, -, e⟩ := hV.artin j hST le bc inj' card (hμ subset_rfl) hΘ (h₁ has₁.1) hF (h₁ has₁.2) (.inl pF)
  have large := hV.artin j subset_rfl le bc inj' card (hμ hST) hF (h₁ has₁.2) hF (h₁ has₁.2) (.inl pF)
  refine ⟨fun t => prim_of_sim large t (Finset.prod_induction _ (fun x : (edge B L T).𝔸 Λ => x.Primitive)
    (fun _ _ a b => (Edge.primitive_mul _).2 ⟨a, b⟩) (Edge.primitive_of_isUnit _ isUnit_one) fun k _ => pF k t), ?_⟩
  choose hr' sp using fun k => AtAux.spec_twist (E := edge B L S) f (r k) (hr k) (V.Θ X (ν k) S true)
  replace e := congrArg ((edge B L S).spec f) (e true)
  beta_reduce at e
  rw [down, AtAux.spec_map, map_mul, map_prod, Edge.ofD, Edge.spec_map, Finset.prod_congr rfl fun k _ => sp k] at e
  have ov' (k) (_ : k ∈ Finset.univ) := (edge B L S).isOver_twist _ (hr' k) (ov k)
  refine (Cross.of_eq pt (prod_mem (S := Bdry.dagger _ _) ov') (Edge.isOver_map (.id Λ') _ ov₁) e).congr ?_ (Edge.val_map _ pt _ (.id Λ') ov₁)
  filter_upwards [(edge B L S).val_prod pt _ ov', eventually_all.2 fun k => (edge B L S).val_twist pt _ (hr' k) (ξ k) (hι k) (ov k)] with χ a b
  exact a.trans (Finset.prod_congr rfl fun k _ => by rw [b, mul_comm])

theorem artin [IsIso B] [Fact (IsLevel L₁.toSubgroup S)] [Fact (IsLevel L.toSubgroup T)] (hV : V.IsNormalisedByLocalModel) (le : L₁ ≤ L) (j : Λ₁ →+* Λ) [IsLocalHom j]
    (hι : ι.comp j = ι₁) (bc : X.Rel X₁ j fun _ => ArtinSoluble.Z.Form.IsBC) (wide : ∀ k, Wide B X.S₀ (ν k) S) (wide₁ : Wide B X₁.S₀ ν₁ S) (hST : S ⊆ T)
    (prim : ∀ k t, (V.Θ X (ν k) T t).Primitive) (hη : Above 1 η η₁) (inj : Function.Injective fun k => whole (ν k) (ξ k))
    (card : Fintype.card I = L₁.toSubgroup.relIndex L) (res : ∀ k (g : L₁.toSubgroup), whole (ν k) (ξ k) ⟨g, le g.2⟩ = algebraMap ℂ_[p] C (ν₁ g))
    (mu : ∀ k g (c : ℂ_[p]), algebraMap ℂ_[p] C c = ξ k g → ∃ r, ι r = algebraMap ℂ_[p] A c ∧ ∀ x ∈ X.pts, x r = algebraMap ℂ_[p] _ c) :
    Matches 1 Z Z₁ (Cl.map le (subset_refl S)) ξ := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  subst hι
  have hL : ∀ g ∈ L₁.toSubgroup, 1 * g * 1⁻¹ ∈ L.toSubgroup := fun g h => by rw [inv_one, one_mul, mul_one]; exact le h
  have res' (k) (g : L₁.toSubgroup) : whole (ν k) (ξ k) ⟨_, hL g g.2⟩ = algebraMap ℂ_[p] C (ν₁ g) := by simpa using res k g
  have card' : Fintype.card I * L.toSubgroup.index = L₁.toSubgroup.index := card ▸ Subgroup.relIndex_mul_index le
  obtain ⟨k₀⟩ : Nonempty I := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero (left_ne_zero_of_mul (card' ▸ Subgroup.FiniteIndex.index_ne_zero)))
  have : Fact (IsLevel L₁.toSubgroup T) := ⟨(Fact.out : IsLevel L.toSubgroup T).mono le⟩
  obtain ⟨pr, cross⟩ := cross_artin (.id Λ) (Z k₀).point hV le j bc (fun k => (wide k).unr) hST
    (fun k => ⟨((Z k).hasΘ S (wide k)).1, ((Z k).hasΘ T ((wide k).mono hST)).1⟩) ⟨(Z₁.hasΘ S wide₁).1, (Z₁.hasΘ T (wide₁.mono hST)).1⟩ prim inj card res mu
    (fun k => Edge.isOver_map _ _ (((Z k).hasΘ S (wide k)).2 true)) (Edge.isOver_map _ _ ((Z₁.hasΘ S wide₁).2 true))
  exact compare Z Z₁ (one_mem _) (one_mem _) hL (by simp) wide wide₁ (fun k => ⟨T, ‹_›, hST, prim k⟩)
    ⟨T, ‹_›, hST, fun t => Edge.primitive_of_map j _ (pr t)⟩ hη inj card' res' (cross.congr (.of_forall fun _ => by simp only [Edge.spec_id])
      (((isHom_map B le (subset_refl S)).tendsto C).eventually (Edge.val_spec _ (Z k₀).point j ((Z₁.hasΘ S wide₁).2 true))))
end

variable {ν : Ch L} (Z : Multivector C V 𝔏 X ν ι η) (Z₁ : Multivector C V 𝔏₁ X₁ ν₁ ι₁ η₁)

theorem conj [IsIso B] [Fact (IsLevel L.toSubgroup T)] [Fact (IsLevel L₁.toSubgroup T₁)] (hV : V.IsNormalisedByLocalModel) (hE : a ∈ B.LimitFieldOfE) (h₀ : a ∈ B.E₀)
    (hL : ∀ g, a * g * a⁻¹ ∈ L.toSubgroup ↔ g ∈ L₁.toSubgroup) (hS : ∀ w, a • w ∈ S ↔ w ∈ S₁) (hT : ∀ w, a • w ∈ T ↔ w ∈ T₁)
    (j : Λ₁ →+* Λ) [IsLocalHom j] (hι : ι.comp j = ι₁) {a' : ℕ → GQ} (e : a⁻¹ * ofSeq p a' ∈ L₁)
    (r : X.Rel X₁ j fun m π π₁ => π₁.IsConj (a' m) π) (wide : Wide B X.S₀ ν S) (wide₁ : Wide B X₁.S₀ ν₁ S₁) (hST : S ⊆ T)
    (prim : ∀ t, (V.Θ X ν T t).Primitive) (hη : Above a η η₁) (res : ν₁ = Ch.conj ν a fun g => (hL g).2) :
    Matches a (fun _ : Unit => Z) Z₁ (Cl.conj a (fun g => (hL g).2) fun w => (hS w).1) 1 := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  subst hι res
  have sub : S₁ ⊆ T₁ := fun w h => (hT w).1 (hST ((hS w).2 h))
  obtain ⟨h, ov⟩ := Z.hasΘ S wide
  obtain ⟨h₁, ov₁⟩ := Z₁.hasΘ S₁ wide₁
  have k := (Z.hasΘ T (wide.mono hST)).1
  have k₁ := (Z₁.hasΘ T₁ (wide₁.mono sub)).1
  obtain ⟨b, -, -, eq⟩ := hV.conj j hST hE h₀ hL hS hT e r h h₁ k k₁ prim
  exact compare _ Z₁ hE h₀ _ _ (fun _ => wide) wide₁ (fun _ => ⟨T, ‹_›, hST, prim⟩)
    ⟨T₁, ‹_›, sub, fun t => Edge.primitive_of_map j _ (prim_of_sim (hV.conj j subset_rfl hE h₀ hL hT hT e r k k₁ k k₁ prim) t (prim t))⟩ hη
    (Function.injective_of_subsingleton _)
    ((one_mul _).trans ((L.toSubgroup.index_comap_of_surjective (f := (MulAut.conj a).toMonoidHom) (MulAut.conj a).surjective).symm.trans
      (congrArg _ (Subgroup.ext hL)))) (fun _ _ => mul_one _)
    ((Cross.of_eq Z.point (ov true) (Edge.isOver_map j _ (ov₁ true)) (eq true)).congr (by simp) (Edge.val_map _ Z.point _ j (ov₁ true)))

end ArtinSoluble.L.Multivectors.Multivector
