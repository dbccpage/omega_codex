import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.RegularityAlongPolarisation.RegularLattices

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Far.Double

open CategoryTheory Grand.Limit RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Infinity.True.Inverse.Down Diagonal Diagonal.PartialClassEmbedding
open scoped ENNReal NNReal

attribute [local instance] HasDerivedCategory.standard

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

section

variable {r : ℕ} {R U V W : Type} [Ring R] [BigLength R] [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

theorem defect_le_add_of_shortExact {σ : _ →+* Module.End R U} {ρ : _ →+* Module.End R V} {τ : _ →+* Module.End R W} {A B C} (x : Keeps (spaceDeg r) σ A) (y : Keeps (spaceDeg r) ρ B)
    (z : Keeps (spaceDeg r) τ C) {f g} (p : Commutes σ ρ f) (q : Commutes ρ τ g) (inj : Function.Injective f) (ker : ∀ a, (A a).map f = B a ⊓ g.ker)
    (onto : ∀ a, (B a).map g = C a) (a) : koszulIrregularity ρ B a ≤ koszulIrregularity σ A a + koszulIrregularity τ C a ∧ koszulIrregularity σ A a ≤ koszulIrregularity ρ B a + koszulIrregularity τ C a := by
  rw [x.koszulIrregularity_eq_total, y.koszulIrregularity_eq_total, z.koszulIrregularity_eq_total]
  refine (total_ext (ext_one (S := .mk (x.hom y p fun a v m => ((ker a).le ⟨v, m, rfl⟩).1) (y.hom z q fun a v m => (onto a).le ⟨v, m, rfl⟩)
    (by ext a v; exact ((ker a).le ⟨v.1, v.2, rfl⟩).2)) ((GrMod.shortExact_iff _).2 fun a => .mk' ?_ ?_ ?_)) _ a).imp_right fun k => by
      first | exact k.2 | exact k.2.trans_eq (add_comm ..)
  · exact (ShortComplex.moduleCat_exact_iff _).2 fun v e => let ⟨w, m, k⟩ := (ker a).ge ⟨v.2, congr(($e).1)⟩; ⟨⟨w, m⟩, Subtype.ext k⟩
  · exact (ModuleCat.mono_iff_injective _).2 fun _ _ e => Subtype.ext (inj congr(($e).1))
  exact (ModuleCat.epi_iff_surjective _).2 fun w => let ⟨v, m, e⟩ := (onto a).ge w.2; ⟨⟨v, m⟩, Subtype.ext e⟩

theorem defect_inf_le₂ {ρ : _ →+* Module.End R V} {Y Z} (y : Keeps (spaceDeg r) ρ Y) (z : Keeps (spaceDeg r) ρ Z) (a) :
    koszulIrregularity ρ (Y ⊓ Z) a ≤ koszulIrregularity ρ Y a + koszulIrregularity ρ Z a + koszulIrregularity ρ (Y ⊔ Z) a := by
  have both : Keeps (spaceDeg r) ((LinearMap.prodMapRingHom R V V).comp (ρ.prod ρ)) fun a => (Y a).prod (Z a) := fun _ _ _ m _ k => ⟨y m _ k.1, z m _ k.2⟩
  have meet : Keeps (spaceDeg r) ρ (Y ⊓ Z) := fun _ _ _ m _ k => ⟨y m _ k.1, z m _ k.2⟩
  refine (defect_le_add_of_shortExact meet both (y.sup z) (f := .prod .id (-.id)) (g := .coprod .id .id) (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => congrArg Prod.fst)
    (fun a => ?_) (fun a => by simp [LinearMap.map_coprod_prod]) a).2.trans (add_le_add (defect_le_add_of_shortExact y both z (f := .inl ..) (g := .snd ..) (fun _ _ => by simp) (fun _ _ => rfl)
      LinearMap.inl_injective (fun a => ?_) (fun a => ?_) a).1 le_rfl)
  · ext ⟨u, v⟩; simp [add_eq_zero_iff_neg_eq]; aesop
  · ext ⟨u, v⟩; aesop
  exact le_antisymm (Submodule.map_le_iff_le_comap.2 fun _ => And.right) fun v m => ⟨(0, v), ⟨zero_mem _, m⟩, rfl⟩

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {𝔸 : Axes 𝒜 r} {ρ : B →+* Module.End R V}

theorem nearlyRegular_inf {b η Y Z Γ} (y : Keeps 𝒜 ρ Y) (z : Keeps 𝒜 ρ Z) (g : Keeps 𝒜 ρ Γ) (p : IsNearlyRegularLattice 𝔸 ρ b Y η) (q : IsNearlyRegularLattice 𝔸 ρ b Z η) (s : IsNearlyRegularLattice 𝔸 ρ b Γ η)
    (near : ∀ n ≤ b, letI a := n • 𝔸.h; 𝔤 (Y a ⊔ Z a) (Γ a) ≤ η ∧ 𝔤 (Γ a) (Y a ⊔ Z a) ≤ η) : IsNearlyRegularLattice 𝔸 ρ b (Y ⊓ Z) ((2 ^ (r + 2) + 3) * η) := by
  have ray {N} (k : Keeps 𝒜 ρ N) : Keeps (spaceDeg r) (ρ.comp 𝔸.toSpace.ring) (N ∘ 𝔸.toSpace.deg) := k.toSpace 𝔸
  refine ⟨fun n l => ne_top_of_le_ne_top (p.finite l) (QuaternionForms.Gauge.mono_left _ inf_le_left), fun a u v => (defect_inf_le₂ (ray y) (ray z) a).trans ?_⟩
  grw [((ray y).sup (ray z)).koszulIrregularity_le_add (c := η) (ray g) fun n i j => ?_, p.flaw a u v, q.flaw a u v, s.flaw a u v]
  · exact le_of_eq (by push_cast; ring)
  lift n to ℕ using by omega
  simpa only [Pi.sup_apply, Function.comp, show 𝔸.toSpace.deg n = n • 𝔸.h from natCast_zsmul ..] using near n (by omega)

end

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H h : (convex P).Convex} {A : Native X} {N : ℕ} {δ : ℝ} {m η : ℝ≥0} {dom : H.1 ∈ Deg h} {Y Z Γ : Deg h → A.Sub}

theorem isRegular_inf (y : Slow.IsRegular N δ m η dom Y) (z : Slow.IsRegular N δ m η dom Z) (g : Slow.IsRegular N δ m η dom Γ)
    (near : ∀ n ≤ more d N + 3 * d, letI a := Slow.lift dom ((n : ℝ) • Tests.Space.polar H); 𝔤 (Y a ⊔ Z a) (Γ a) ≤ η ∧ 𝔤 (Γ a) (Y a ⊔ Z a) ≤ η) :
    Slow.IsRegular N δ m ((2 ^ (d + 2) + 3) * η) dom (Y ⊓ Z) := by
  have slow {Z} (k : Slow.IsRegular N δ m η dom Z) : A.Lattice (Z <| Slow.lift dom ·) := ⟨fun a b => @k.maps (Slow.lift dom a) (Slow.lift dom b), fun _ => k.finite _⟩
  have long := Test.lt_more (r := d) (b := N)
  refine ⟨⟨fun _ _ s m _ k => ⟨y.maps s m k.1, z.maps s m k.2⟩, fun a => ne_top_of_le_ne_top (y.finite a) (QuaternionForms.Gauge.mono_left _ inf_le_left)⟩,
    nearlyRegular_inf (slow y).keeps (slow z).keeps (slow g).keeps y.fair z.fair g.fair fun n l => ?_,
    nearlyRegular_inf ((slow y).twist _).keeps ((slow z).twist _).keeps ((slow g).twist _).keeps y.later z.later g.later fun n l => ?_,
    fun n o => (QuaternionForms.Gauge.inf_inf ..).trans ((add_le_add (y.margin n o) (z.margin n o)).trans ?_), (QuaternionForms.Gauge.mono_left _ inf_le_left).trans y.bounded⟩
  · simpa only [Nat.cast_smul_eq_nsmul] using! near n (by omega)
  · simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_smul, Nat.cast_smul_eq_nsmul] using! near (n + 3 * d) (by omega)
  rw [← ENNReal.coe_add, ENNReal.coe_le_coe, ← two_mul]; exact mul_le_mul_left (le_add_left (by norm_num)) _

end FormsAsCovers.Summit.Far.Double
