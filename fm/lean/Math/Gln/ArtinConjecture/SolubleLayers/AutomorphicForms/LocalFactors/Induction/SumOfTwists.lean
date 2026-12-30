import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Twists
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.Places
namespace ArtinSoluble.X.D10.InducedFactors
open ArtinSoluble.Z

theorem Weak.prod_hom {B E : Type} [Group B] [Fintype B] [Field E] (e : B →* Eˣ) (x : E) :
    ∏ b, (1 - e b * x) = (1 - x ^ Nat.card e.range) ^ Nat.card e.ker := by
  classical
  obtain ⟨ζ, o⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := e.range)
  have pr : IsPrimitiveRoot ζ.1.1 (Nat.card e.range) := by simpa [o] using IsPrimitiveRoot.orderOf ζ
  have pos := Nat.card_pos (α := e.range)
  have := pr.pow_sub_pow_eq_prod_sub_mul 1 x pos
  rw [one_pow] at this
  rw [this, ← Finset.prod_pow, ← Finset.prod_fiberwise_of_maps_to' (g := fun b => (e b).1) (fun b _ => (Polynomial.mem_nthRootsFinset pos 1).2
    (congrArg (·.1.1) (pow_card_eq_one' (x := e.rangeRestrict b)))) (1 - · * x)]
  refine Finset.prod_congr rfl fun z m => ?_
  obtain ⟨i, -, rfl⟩ := pr.eq_pow_of_pow_eq_one ((Polynomial.mem_nthRootsFinset pos 1).1 m)
  obtain ⟨b, hb⟩ := pow_mem ζ.2 i
  rw [Finset.prod_const, ← Nat.card_congr (e.fiberEquivKer b), ← Nat.card_eq_finsetCard]
  exact congrArg _ (Nat.card_congr (.subtypeEquivRight (by simp [hb, Units.ext_iff])))

theorem Weak.dual {G I E : Type} [Group G] [Fintype I] [Field E] [IsAlgClosed E] [CharZero E] (H : Subgroup G) [H.FiniteIndex] (χ : I → G →* Eˣ)
    (inj : Function.Injective χ) (card : Fintype.card I = H.index) (one : ∀ i, ∀ g ∈ H, χ i g = 1) :
    ∃ (A : Type) (_ : CommGroup A) (_ : Finite A) (ψ : G →* A), Function.Surjective ψ ∧ ψ.ker = H ∧
      ∀ g (x : E), ∏ i, (1 - χ i g * x) = (1 - x ^ orderOf (ψ g)) ^ (Subgroup.zpowers (ψ g)).index := by
  obtain ⟨A, _, ψ, c, sur, le, rfl⟩ : ∃ (A : Type) (_ : CommGroup A) (ψ : G →* A) (c : I → A →* Eˣ), Function.Surjective ψ ∧ H ≤ ψ.ker ∧
      χ = fun i => (c i).comp ψ := ⟨_, inferInstance, (MonoidHom.pi χ).rangeRestrict, fun i => (Pi.evalMonoidHom (fun _ => Eˣ) i).comp (Subgroup.subtype _),
    MonoidHom.rangeRestrict_surjective _, fun g h => Subtype.ext (funext fun i => one i g h), rfl⟩
  have ix : ψ.ker.index = Nat.card A := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ sur).toEquiv
  have fin : Finite A := Nat.finite_of_card_ne_zero (ix ▸ (Subgroup.finiteIndex_of_le le).1)
  have du := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A E
  have := Fintype.ofFinite (A →* Eˣ)
  rw [Fintype.card_eq_nat_card] at card
  have bij := (inj.of_comp (f := (MonoidHom.comp · ψ))).bijective_of_nat_card_le (by rw [du, card, ← ix]; exact Subgroup.index_antitone le)
  refine ⟨A, _, fin, ψ, sur, le.eq_of_not_lt' fun lt => (Subgroup.index_strictAnti lt).ne' ?_, fun g x => ?_⟩
  · rw [ix, ← du, ← card, Nat.card_eq_of_bijective c bij]
  let e : (A →* Eˣ) →* Eˣ := MonoidHom.eval (ψ g)
  have := Finite.of_surjective _ e.rangeRestrict_surjective
  have := isCyclic_subgroup_units e.range
  have o : Nat.card e.range = orderOf (ψ g) := IsCyclic.exponent_eq_card.symm.trans (Nat.dvd_right_iff_eq.1 fun n => by
    rw [Monoid.exponent_dvd_iff_forall_pow_eq_one, orderOf_dvd_iff_pow_eq_one, e.rangeRestrict_surjective.forall,
      ← CommGroup.forall_apply_eq_apply_iff A (M := E)]
    simp [Subtype.ext_iff, e])
  have k : Nat.card e.ker = (Subgroup.zpowers (ψ g)).index := Nat.eq_of_mul_eq_mul_right (orderOf_pos (ψ g)) (by
    rw [← Nat.card_zpowers, Subgroup.index_mul_card, Nat.card_zpowers, ← o, ← Subgroup.index_ker, Subgroup.card_mul_index, du])
  rw [← o, ← k, ← Weak.prod_hom, ← bij.prod_comp]; rfl

theorem Weak.cyclic {Γ A : Type} [Group Γ] [Group A] {G H D : Subgroup Γ} (le : H ≤ G) (ψ : G →* A) (mem : ∀ g, ψ g = 1 ↔ g.1 ∈ H) {f : Γ} {d : ℕ}
    (m : f ^ d ∈ G) (hf : f ∈ D) (dv : ∀ k, f ^ k ∈ G → d ∣ k) (gen : ∀ g ∈ D, ∃ k : ℕ, (f ^ k)⁻¹ * g ∈ H) :
    (D.subgroupOf G).map ψ = .zpowers (ψ ⟨_, m⟩) := by
  refine le_antisymm ?_ (Subgroup.zpowers_le.2 ⟨⟨_, m⟩, D.pow_mem hf d, rfl⟩)
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨k, q⟩ := gen g hg
  obtain ⟨l, rfl⟩ := dv k (G.inv_mem_iff.1 ((mul_mem_cancel_right g.2).1 (le q)))
  exact Subgroup.mem_zpowers_iff.2 ⟨l, by rw [zpow_natCast, ← inv_mul_eq_one, ← map_pow, ← map_inv, ← map_mul, mem]; rwa [pow_mul] at q⟩

set_option maxHeartbeats 400000 in
theorem weak_induction_of_baseChange {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) {π π₁ : Form} (h : π.IsBC π₁) {I : Type} [Fintype I] {α : I → GQ → ℂ_[p]}
    {π' : I → Form} (card : Fintype.card I = π₁.G.relIndex π.G) (hα : ∀ i, IsChar π.G Set.univ (α i) ∧ ∀ g ∈ π₁.G, α i g = 1)
    (ne : ∀ i j, i ≠ j → ∃ g ∈ π.G, α i g ≠ α j g) (tw : ∀ i, π.IsTwist ι (α i) (π' i)) :
    ∀ᶠ v in almostAll, ∃ s : Finset QPlace, Set.BijOn π₁.pl s (π₁.pl '' {w | π.pl w = π.pl v}) ∧
      ∏ i, (π' i).euler ((π' i).pl v) = ∏ w ∈ s, (π₁.euler (π₁.pl w)).comp (Polynomial.X ^ (resDeg π₁.G w / resDeg π.G w)) := by
  classical
  have := π₁.G.quotient_finite_of_isOpen π₁.isOpen
  have := π₁.G.finiteIndex_of_finite_quotient
  obtain ⟨χ, hχ⟩ : ∃ χ : I → π.G →* ℂ_[p]ˣ, ∀ i g, (χ i g).1 = α i g :=
    ⟨fun i => MonoidHom.toHomUnits ⟨⟨fun g => α i g, (hα i).1.one⟩, fun a b => (hα i).1.mul a a.2 b b.2⟩, fun _ _ => rfl⟩
  obtain ⟨A, _, _, ψ, sur, ker, pr⟩ := Weak.dual (π₁.G.subgroupOf π.G) χ (fun i j e => by_contra fun n =>
    let ⟨g, m, k⟩ := ne i j n; k (by rw [← hχ i ⟨g, m⟩, e, hχ])) card fun i g m => Units.ext ((hχ i g).trans ((hα i).2 g m))
  have mem (g : π.G) : ψ g = 1 ↔ g.1 ∈ π₁.G := SetLike.ext_iff.1 ker g
  have nor (a : π.G) (g) : a.1 * g * a.1⁻¹ ∈ π₁.G ↔ g ∈ π₁.G :=
    ((Subgroup.normal_subgroupOf_iff_le_normalizer h.le).1 (ker ▸ ψ.normal_ker) a.2 g).symm
  choose r hr using sur
  obtain ⟨n, hn⟩ := QPlace.exists_ram_bound π₁.isOpen
  filter_upwards [h.frob, Filter.eventually_all.2 fun i => (tw i).frob, Filter.eventually_all.2 fun a => (h.isConj (r a).2 (nor _)).frob,
    (PartialLFunctionIdentity.ae_iff (P := (·.I ≤ π₁.G))).2 ⟨n + 1, fun v l => hn v (by omega)⟩] with v ⟨a, e, e₁⟩ t cj un
  obtain ⟨φ, fr, gen⟩ : ∃ φ : π.G, IsFrob π.G v φ ∧ (v.D.subgroupOf π.G).map ψ = .zpowers (ψ φ) := by
    obtain ⟨f, hf⟩ := v.exists_isFrob
    obtain ⟨d, hd, sp⟩ : ∃ d, resDeg π.G v = d ∧ ∀ j : ℕ, f ^ j ∈ v.D ⊓ π.G ⊔ v.I ↔ d ∣ j := by
      unfold Form.G; exact ⟨_, rfl, (Main.LayerFamilies.resDeg_spec (k := π.K) hf).2⟩
    have m : f ^ d ∈ π.G := sup_le inf_le_right (un.trans h.le) ((sp d).2 dvd_rfl)
    refine ⟨⟨_, m⟩, ⟨m, f, hf, by rw [hd]; simp⟩, Weak.cyclic h.le ψ mem m hf.mem_D
      (fun k a => (sp k).1 (Subgroup.mem_sup_left (Subgroup.mem_inf.2 ⟨v.D.pow_mem hf.mem_D k, a⟩))) fun g hg => ?_⟩
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one π₁.isOpen π₁.G.one_mem
    obtain ⟨k, j, hj, q⟩ := hf.generates (U := U.toSubgroup) U.isOpen hg
    exact ⟨k, by simpa [mul_assoc] using π₁.G.mul_mem (un hj) (hU (QuotientGroup.eq.1 q.symm))⟩
  have deg : resDeg π₁.G v / resDeg π.G v = orderOf (ψ φ) := by
    refine Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero (π.resDeg_ne_zero v)) ?_
    have d {G} (l : v.I ≤ G) : resDeg G v = G.relIndex v.D := by rw [resDeg, sup_eq_left.2 (le_inf v.I_le_D l), Subgroup.inf_relIndex_left]
    rw [d un, d (un.trans h.le), ← Nat.card_zpowers, ← gen, ← Subgroup.relIndex_ker, ker, ← v.D.inf_subgroupOf_right,
      Subgroup.relIndex_subgroupOf inf_le_right, inf_comm, Subgroup.relIndex_inf_mul_relIndex, inf_eq_left.2 h.le]
  have same (x y : π.G) : π₁.pl (x.1 • v) = π₁.pl (y.1 • v) ↔ (ψ y : A ⧸ Subgroup.zpowers (ψ φ)) = ψ x := by
    rw [PartialLFunctionIdentity.place_eq_iff_exists_smul₃, QuotientGroup.eq, ← gen]
    refine ⟨fun ⟨g, m, e⟩ => ⟨y⁻¹ * ⟨g, h.le m⟩ * x, ?_, by simp [(mem ⟨g, h.le m⟩).2 m]⟩,
      fun ⟨d, (m : d.1 • v = v), e⟩ => ⟨_, (mem (y * d * x⁻¹)).1 (by simp [e]), by simp [mul_smul, m]⟩⟩
    show (y.1⁻¹ * g * x.1) • v = v
    rw [mul_smul, mul_smul, e, inv_smul_smul]
  have := Fintype.ofFinite (A ⧸ Subgroup.zpowers (ψ φ))
  have inj : Function.Injective (π₁.pl ∘ fun q : A ⧸ Subgroup.zpowers (ψ φ) => (r q.out).1 • v) := fun x y e => by
    simpa only [Function.comp_apply, same, hr, QuotientGroup.out_eq'] using e.symm
  refine ⟨.image (fun q : A ⧸ Subgroup.zpowers (ψ φ) => (r q.out).1 • v) .univ, ?_, ?_⟩
  · rw [Fintype.coe_image_univ]
    refine ⟨Set.forall_mem_range.2 fun q => ⟨_, Form.place_smul₄ (r _).2 v, rfl⟩, inj.injOn_range, ?_⟩
    rintro _ ⟨w, e, rfl⟩
    obtain ⟨g, m, rfl⟩ := PartialLFunctionIdentity.place_eq_iff_exists_smul₃.1 (Eq.symm e)
    exact ⟨_, ⟨ψ ⟨g, m⟩, rfl⟩, (same _ ⟨g, m⟩).2 (by simp [hr])⟩
  rw [Finset.prod_image inj.of_comp.injOn]
  refine Polynomial.map_injective ι ι.injective (Polynomial.funext fun x => ?_)
  have t (i) := t i φ fr
  simp only [Form.H] at t
  have d₁ (a) := resDeg_conj (nor a) v
  have d (a : π.G) := resDeg_conj (G := π.G) (a := a) (fun g => (Subgroup.le_normalizer a.2 g).symm) v
  simp only [cj, d₁, d, Finset.prod_const, Finset.card_univ,
    Fintype.card_eq_nat_card, ← Subgroup.index_eq_card, Polynomial.map_prod, t, e, e₁, deg]
  clear * - pr hχ
  induction a using Multiset.induction with
  | empty => simp [ofRoots]
  | cons z a ih =>
    simp only [Multiset.map_cons, ofRoots_cons, Polynomial.map_mul, Polynomial.mul_comp, mul_pow, Finset.prod_mul_distrib, Polynomial.eval_mul, ih]
    exact congrArg (· * _) (by simpa [Polynomial.eval_prod, hχ, mul_pow, mul_left_comm] using pr φ (ι z * x))

end ArtinSoluble.X.D10.InducedFactors
