import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.LocallyConstantModule

noncomputable section
namespace ProPGrothendieck.SO.V
open Subgroup Multiplicative
@[ext] structure cuH (k : Type) where
  (x y v w z : k)
section
variable {k : Type} [CommRing k]
instance cuH.mul : Mul (cuH k) := ⟨fun a b => ⟨a.x + b.x, a.y + b.y, a.v + b.v, a.w + b.w, a.z + b.z - a.x * b.y + a.v * b.w⟩⟩
instance cuH.one : One (cuH k) := ⟨⟨0, 0, 0, 0, 0⟩⟩
instance cuH.inv : Inv (cuH k) := ⟨fun a => ⟨-a.x, -a.y, -a.v, -a.w, -a.z - a.x * a.y + a.v * a.w⟩⟩
theorem centralExtension_mul (a b : cuH k) : a * b = ⟨a.x + b.x, a.y + b.y, a.v + b.v, a.w + b.w, a.z + b.z - a.x * b.y + a.v * b.w⟩ := rfl
theorem centralExtension_one : (1 : cuH k) = ⟨0, 0, 0, 0, 0⟩ := rfl
theorem centralExtension_inv (a : cuH k) : a⁻¹ = ⟨-a.x, -a.y, -a.v, -a.w, -a.z - a.x * a.y + a.v * a.w⟩ := rfl
instance cuH.grp : Group (cuH k) := Group.ofLeftAxioms (fun a b c => by simp only [centralExtension_mul]; ext <;> simp only <;> ring) (fun a => by simp [centralExtension_mul, centralExtension_one]) fun a => by
  simp only [centralExtension_mul, centralExtension_inv, centralExtension_one]; ext <;> simp only <;> ring
instance cuH.fin [Finite k] : Finite (cuH k) := .of_injective (fun a => (a.x, a.y, a.v, a.w, a.z)) fun a b e => by
  simp only [Prod.mk.injEq] at e; exact cuH.ext e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2
theorem centralExtension_pow (a : cuH k) (n : ℕ) : a ^ n = ⟨n * a.x, n * a.y, n * a.v, n * a.w, n * a.z + n.choose 2 * (a.v * a.w - a.x * a.y)⟩ := by
  induction n with
  | zero => simp [centralExtension_one]
  | succ n i => rw [pow_succ, i, centralExtension_mul, Nat.choose_succ_succ' n 1]; ext <;> simp <;> ring
theorem centralExtension_commutator_eq (a b : cuH k) : a * b * a⁻¹ * b⁻¹ = ⟨0, 0, 0, 0, a.v * b.w - b.v * a.w - (a.x * b.y - b.x * a.y)⟩ := by
  simp only [centralExtension_mul, centralExtension_inv]; ext <;> simp only <;> ring
theorem centralExtension_prod_central {g : ℕ} (c : Fin g → k) : (List.ofFn fun i => (⟨0, 0, 0, 0, c i⟩ : cuH k)).prod = ⟨0, 0, 0, 0, ∑ i, c i⟩ := by
  induction g with
  | zero => simp [centralExtension_one]
  | succ g i => rw [List.ofFn_succ, List.prod_cons, i, centralExtension_mul, Fin.sum_univ_succ]; simp
theorem centralExtension_relator {g : ℕ} (a b : Fin g → cuH k) : rel a b = ⟨0, 0, 0, 0, ∑ i, ((a i).v * (b i).w - (b i).v * (a i).w - ((a i).x * (b i).y - (b i).x * (a i).y))⟩ := by
  simp only [rel, centralExtension_commutator_eq, centralExtension_prod_central]
theorem centralExtension_commutator_le_center : _root_.commutator (cuH k) ≤ center (cuH k) := Subgroup.commutator_le.2 fun a _ b _ => mem_center_iff.2 fun c => by
  rw [commutatorElement_def, centralExtension_commutator_eq]; simp [centralExtension_mul, add_comm]
def cuP (f : cuH k → k) (h : ∀ a b, f (a * b) = f a + f b) : cuH k →* Multiplicative k := .mk' (fun a => ofAdd (f a)) fun a b => congrArg ofAdd (h a b)
end
variable {p : ℕ} [hp : Fact p.Prime]
theorem centralExtension_pow_prime (o : p ≠ 2) (a : cuH (ZMod p)) : a ^ p = 1 := by
  rw [centralExtension_pow, (ZMod.natCast_eq_zero_iff _ _).2 (hp.out.dvd_choose_self two_ne_zero (hp.out.two_le.lt_of_ne' o))]; simp [centralExtension_one]
theorem multiplicative_zmod_pow_prime (a : Multiplicative (ZMod p)) : a ^ p = 1 := toAdd.injective (by simp)
theorem map_relator₂ {G H : Type} [Group G] [Group H] (t : G →* H) {g : ℕ} (a b : Fin g → G) : t (rel a b) = rel (t ∘ a) (t ∘ b) := by
  simp [rel, map_list_prod, List.map_ofFn, Function.comp_def]
variable (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p)
theorem existsUnique_character_of_generators (α β : Fin Y.g → ZMod p) : ∃! t : Y.Q →* Multiplicative (ZMod p), IsLocallyConstant t ∧ t ∘ Y.a = ofAdd ∘ α ∧ t ∘ Y.b = ofAdd ∘ β :=
  Y.sf.2.2 _ (fun a => ⟨1, by simpa using multiplicative_zmod_pow_prime a⟩) _ _ (by simp [rel])
theorem zmod_character_ext_on_generators {t t' : Y.Q →* Multiplicative (ZMod p)} (l : IsLocallyConstant t) (l' : IsLocallyConstant t') (a : t ∘ Y.a = t' ∘ Y.a) (b : t ∘ Y.b = t' ∘ Y.b) : t = t' :=
  (existsUnique_character_of_generators Y (toAdd ∘ t' ∘ Y.a) (toAdd ∘ t' ∘ Y.b)).unique ⟨l, a, b⟩ ⟨l', rfl, rfl⟩
theorem exists_character_ker_eq_of_index (U : Subgroup Y.Q) (o : IsOpen (U : Set Y.Q)) (i : U.index = p) : ∃ χ : Y.Q →* Multiplicative (ZMod p), IsLocallyConstant χ ∧ χ.ker = U := by
  obtain ⟨O, hO⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o U.one_mem
  obtain ⟨e, he⟩ := Y.pro O.toOpenSubgroup
  have k : (QuotientGroup.mk' O.toSubgroup).ker ≤ U := by rw [QuotientGroup.ker_mk']; exact hO
  have j := (index_map_eq U (QuotientGroup.mk'_surjective _) k).trans i
  have he : Nat.card (Y.Q ⧸ O.toSubgroup) = p ^ e := he
  have n : U.Normal := by
    rw [← comap_map_eq_self k]
    refine (normal_of_index_eq_minFac_card ?_).comap _
    rw [j, he, hp.out.pow_minFac]
    rintro rfl
    exact hp.out.not_dvd_one (by simpa [j, he] using (U.map (QuotientGroup.mk' O.toSubgroup)).index_dvd_card)
  let f : Y.Q ⧸ U ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq i (by simp)
  have : DiscreteTopology (Y.Q ⧸ U) := QuotientGroup.discreteTopology o
  exact ⟨f.toMonoidHom.comp (QuotientGroup.mk' U), ((IsLocallyConstant.of_discrete f).comp_continuous QuotientGroup.continuous_mk :), Subgroup.ext fun x => by simp⟩
theorem exists_symplectic_dual_eq_one {χ : Y.Q →* Multiplicative (ZMod p)} (l : IsLocallyConstant χ) (n : χ ≠ 1) : ∃ α β : Fin Y.g → ZMod p, ∑ i, ((χ (Y.a i)).toAdd * β i - (χ (Y.b i)).toAdd * α i) = 1 := by
  by_contra! h
  refine n (zmod_character_ext_on_generators Y l (.const 1) (funext fun i => by_contra fun o => h 0 (Pi.single i (χ (Y.a i)).toAdd⁻¹) ?_) (funext fun i => by_contra fun o => h (Pi.single i (-(χ (Y.b i)).toAdd⁻¹)) 0 ?_))
  · simp [Pi.single_apply, mul_inv_cancel₀ (show (χ (Y.a i)).toAdd ≠ 0 from o)]
  · simp [Pi.single_apply, mul_inv_cancel₀ (show (χ (Y.b i)).toAdd ≠ 0 from o)]
theorem exponentPQuotientStatement_holds : ExponentPQuotientStatement := by
  intro p hp Y W hW
  have wk : ∀ t : Y.Q →* Multiplicative (ZMod p), IsLocallyConstant t → W ≤ t.ker := fun t => hW _ t multiplicative_zmod_pow_prime (by rw [CommGroup.center_eq_top]; exact le_top)
  let i0 : Fin Y.g := ⟨0, by have := Y.sf.1; omega⟩
  obtain ⟨α, ⟨lα, αa, αb⟩, -⟩ := existsUnique_character_of_generators Y (Pi.single i0 1) 0
  obtain ⟨β, ⟨lβ, βa, βb⟩, -⟩ := existsUnique_character_of_generators Y 0 (Pi.single i0 1)
  have dg : ∑ i, ((α (Y.a i)).toAdd * (β (Y.b i)).toAdd - (α (Y.b i)).toAdd * (β (Y.a i)).toAdd) = 1 := by
    simp [show ∀ i, α (Y.a i) = _ from congrFun αa, show ∀ i, α (Y.b i) = _ from congrFun αb, show ∀ i, β (Y.b i) = _ from congrFun βb, Pi.single_apply]
  refine ⟨fun g h => (α g).toAdd * (β h).toAdd, ⟨((lα.comp toAdd).comp_continuous continuous_fst).mul ((lβ.comp toAdd).comp_continuous continuous_snd), fun g h k => by simp; ring⟩,
    fun g w m => by simp [show α w = 1 from wk α lα m], fun _ g w m => by simp [show β w = 1 from wk β lβ m], fun u hu => ?_, fun U o i => ?_⟩
  · let t : Y.Q →* cuH (ZMod p) := .mk' (fun g => ⟨(α g).toAdd, (β g).toAdd, 0, 0, u g⟩) fun g h => by
      have := (isCoboundaryOn_top_iff.1 hu).2 g h
      rw [centralExtension_mul]; ext <;> simp at this ⊢
      linear_combination this
    have := congrArg cuH.z (map_relator₂ t Y.a Y.b)
    rw [Y.sf.2.1, map_one, centralExtension_relator] at this
    simp [t, centralExtension_one, Finset.sum_neg_distrib, -neg_sub, dg] at this
  obtain ⟨χ, lχ, rfl⟩ := exists_character_ker_eq_of_index Y U o i
  obtain ⟨γ, δ, e⟩ := exists_symplectic_dual_eq_one Y lχ (by rintro rfl; exact hp.out.ne_one (by simpa using i.symm))
  obtain ⟨t, ⟨lt, ta, tb⟩, -⟩ := Y.sf.2.2 (cuH (ZMod p)) (fun a => ⟨1, by simpa using centralExtension_pow_prime Y.odd a⟩) (fun i => ⟨(α (Y.a i)).toAdd, (β (Y.a i)).toAdd, (χ (Y.a i)).toAdd, γ i, 0⟩)
    (fun i => ⟨(α (Y.b i)).toAdd, (β (Y.b i)).toAdd, (χ (Y.b i)).toAdd, δ i, 0⟩) (by rw [centralExtension_relator, Finset.sum_sub_distrib, e, dg, sub_self, centralExtension_one])
  have q : ∀ f h (s : Y.Q →* Multiplicative (ZMod p)), IsLocallyConstant s → cuP f h ∘ t ∘ Y.a = s ∘ Y.a → cuP f h ∘ t ∘ Y.b = s ∘ Y.b → ∀ g, f (t g) = (s g).toAdd := fun f h s l a b g =>
    congrArg toAdd (DFunLike.congr_fun (zmod_character_ext_on_generators Y (t := (cuP f h).comp t) (lt.comp (cuP f h)) l a b) g)
  have qx := q cuH.x (fun _ _ => rfl) α lα (by rw [ta]; rfl) (by rw [tb]; rfl)
  have qy := q cuH.y (fun _ _ => rfl) β lβ (by rw [ta]; rfl) (by rw [tb]; rfl)
  have qv := q cuH.v (fun _ _ => rfl) χ lχ (by rw [ta]; rfl) (by rw [tb]; rfl)
  refine ⟨wk χ lχ, fun g => (t g).z, fun g w m => by simp [show t w = 1 from hW _ t (centralExtension_pow_prime Y.odd) centralExtension_commutator_le_center lt m], (lt.comp cuH.z).comp_continuous continuous_subtype_val, fun g m h _ => ?_⟩
  simp [centralExtension_mul, qx, qy, qv, show χ g = 1 from m]
end ProPGrothendieck.SO.V
