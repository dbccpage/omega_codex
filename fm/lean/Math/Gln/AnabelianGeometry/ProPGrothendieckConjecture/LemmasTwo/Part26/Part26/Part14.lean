import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part27
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part21
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part13

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.Z
open ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.G
open AbsoluteGrothendieck.L0 (Qb)
theorem exists_normal_subgroup_index_dvd_inter_eq {D : Type} [Group D] (I A : Subgroup D) [I.Normal] (N : Subgroup A) [n : N.Normal] (h : ∀ d, ∃ a : A, a.1⁻¹ * d ∈ I) (k : ∀ a : A, a.1 ∈ I → a ∈ N) :
    ∃ O : Subgroup D, O.Normal ∧ O.index ∣ N.index ∧ I ≤ O ∧ ∀ a : A, a.1 ∈ O ↔ a ∈ N := by
  let f := (QuotientGroup.mk' I).comp A.subtype
  have s : Function.Surjective f := fun x => x.inductionOn fun d => (h d).imp fun a o => QuotientGroup.eq.2 o
  have := n.map f s
  refine ⟨(N.map f).comap (QuotientGroup.mk' I), inferInstance, ?_, fun i o => ⟨1, one_mem _, (map_one f).trans ((QuotientGroup.eq_one_iff i).2 o).symm⟩, fun a => ⟨fun ⟨b, o, e⟩ => ?_, fun o => ⟨a, o, rfl⟩⟩⟩
  · rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective I)]
    exact N.index_map_dvd s
  · exact (mul_mem_cancel_left (inv_mem o)).1 (k (b⁻¹ * a) (QuotientGroup.eq.1 e))
theorem exists_locallyConstant_character_root {Q K : Type} [Group Q] [TopologicalSpace Q] [Field K] [IsAlgClosed K] {l g e : ℕ} (hl : l.Prime) {a b : Fin g → Q} (s : IsProPSurfaceGroup l a b) (χ : Q →* Kˣ) (c : IsLocallyConstant χ) (h : ∀ x, χ x ^ l ^ e = 1) (j : ℕ) :
    ∃ t : Q →* K, IsLocallyConstant t ∧ ∀ x, t x ^ l ^ j = χ x := by
  have : NeZero (l ^ (j + e)) := ⟨pow_ne_zero _ hl.ne_zero⟩
  let G := rootsOfUnity (l ^ (j + e)) K
  have pg : IsPGroup l G := fun x => ⟨j + e, Subtype.ext x.2⟩
  have r : ∀ α β : Fin g → G, rel α β = 1 := fun α β => by simp [rel]
  let ψ : Q →* G := χ.codRestrict G fun x => show χ x ^ l ^ (j + e) = 1 by rw [pow_add, pow_mul', h, one_pow]
  have rt : ∀ x, ∃ y : G, y ^ l ^ j = ψ x := fun x => by
    obtain ⟨y, o⟩ := IsAlgClosed.exists_pow_nat_eq (χ x).1 (pow_pos hl.pos j)
    have y0 : y ≠ 0 := fun q => (χ x).ne_zero (by rw [← o, q, zero_pow (pow_ne_zero _ hl.ne_zero)])
    have q : Units.mk0 y y0 ^ l ^ j = χ x := Units.ext o
    exact ⟨⟨Units.mk0 y y0, show _ ^ l ^ (j + e) = 1 by rw [pow_add, pow_mul, q, h]⟩, Subtype.ext q⟩
  choose ρ hρ using rt
  obtain ⟨t, ⟨t1, t2, t3⟩, -⟩ := s.2.2 G pg (ρ ∘ a) (ρ ∘ b) (r _ _)
  have := (s.2.2 G pg (ψ ∘ a) (ψ ∘ b) (r _ _)).unique (y₁ := (powMonoidHom (l ^ j)).comp t) (y₂ := ψ)
    ⟨t1.comp (· ^ l ^ j), funext fun i => (congrArg (· ^ l ^ j) (congrFun t2 i)).trans (hρ _), funext fun i => (congrArg (· ^ l ^ j) (congrFun t3 i)).trans (hρ _)⟩
    ⟨.desc _ Subtype.val c Subtype.val_injective, rfl, rfl⟩
  exact ⟨(Units.coeHom K).comp (G.subtype.comp t), t1.comp fun y => y.1.1, fun x => congrArg (fun y : G => y.1.1) (DFunLike.congr_fun this x)⟩
variable {p : ℕ} [hp : Fact p.Prime]
theorem root_of_unity_eigenvalue_eq_one_of_valuation {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {W} (w : IsSpecialFibrePoint₂ p v W) (σ : RingAut F) (h : ∀ a, σ a ∈ W ↔ a ∈ W) (k : ∀ c : Qb p, σ (algebraMap _ F c) = algebraMap _ F c)
    {u : F} {c ω : Qb p} (r : W.valuation (u - algebraMap _ F c) < 1) (u1 : W.valuation u = 1) (e : σ u = ω • u) {n : ℕ} (o : ω ^ n = 1) (d : ¬ p ∣ n) : ω = 1 := by
  have r' : W.valuation (σ (u - algebraMap _ F c)) < 1 := by
    rw [valuation_lt_one_iff_eq_zero_or_inv_notMem] at r ⊢
    rwa [← map_inv₀, h, EmbeddingLike.map_eq_zero_iff]
  have := W.valuation.map_sub_lt r' r
  rw [map_sub σ, k, e, sub_sub_sub_cancel_right, show ω • u - u = algebraMap _ F (ω - 1) * u by simp [Algebra.smul_def, sub_mul], map_mul, u1, mul_one, valuation_lt_one_iff_eq_zero_or_inv_notMem, ← map_inv₀] at this
  refine this.elim (fun q => sub_eq_zero.1 ((map_eq_zero _).1 q)) fun q => R.eq_one_of_pow_eq_one_of_norm_sub_one_lt₄ d o (not_le.1 fun l => q (w.2.2.1 _ ?_))
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ l
variable (X : Fr p)
theorem value_prime_lt_one_and_ne_zero : X.v p < 1 ∧ (p : X.T.KK) ≠ 0 := by
  rw [← map_natCast (algebraMap (Qb p) _), X.gd.2.1, map_ne_zero, ← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap', map_ne_zero]
  exact ⟨Padic.norm_p_lt_one, Nat.cast_ne_zero.2 hp.out.ne_zero⟩
theorem mem_De_of_mem_In {d} (h : d ∈ X.TowerInertiaSet X.v) : d ∈ X.DecompositionSet₂ X.v := by
  have k : ∀ a, X.v a ≤ 1 → X.v (X.T.af d a) ≤ 1 ∧ (X.v a < 1 → X.v (X.T.af d a) < 1) := fun a o => by
    have := X.gd.1 (X.T.af d a - a) a
    rw [sub_add_cancel] at this
    exact ⟨this.trans (max_le (h a o).le o), fun q => this.trans_lt (max_lt (h a o) q)⟩
  refine a5_iso (X.T.af d : X.T.KK →+* X.T.KK) (value_prime_lt_one_and_ne_zero X).2 (value_prime_lt_one_and_ne_zero X).1 (map_natCast _ p) fun a => ⟨fun o => not_le.1 fun l => ?_, fun o => (k a o.le).2 o⟩
  have a0 : a ≠ 0 := fun q => by norm_num [q] at l
  have := (k a⁻¹ (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ l)).1
  rw [map_inv₀, map_inv₀, inv_le_one₀ (X.v.pos (by simpa using a0))] at this
  exact o.not_ge this
theorem tower_action_apply_inv_apply (d : X.P) (a) : X.T.af d (X.T.af d⁻¹ a) = a := by rw [map_inv]; exact (X.T.af d).apply_symm_apply a
theorem tower_action_mul_apply₂ (d e : X.P) (a) : X.T.af (d * e) a = X.T.af d (X.T.af e a) := by rw [map_mul]; rfl
def towerDecompositionGroup : Subgroup X.P where
  carrier := X.DecompositionSet₂ X.v
  mul_mem' := fun {d e} h k a => by rw [tower_action_mul_apply₂, h, k]
  one_mem' := fun a => by rw [map_one]; rfl
  inv_mem' := fun {d} h a => by rw [← h, tower_action_apply_inv_apply]
def towerInertiaGroup : Subgroup (towerDecompositionGroup X) where
  carrier := {d | d.1 ∈ X.TowerInertiaSet X.v}
  mul_mem' := fun {d e} h k a o => by
    have := X.gd.1 (X.T.af d (X.T.af e a - a)) (X.T.af d a - a)
    rw [d.2, map_sub, sub_add_sub_cancel, ← tower_action_mul_apply₂] at this
    exact this.trans_lt (max_lt (k a o) (h a o))
  one_mem' := fun a _ => by simp
  inv_mem' := fun {d} h a o => by
    rw [← d.2, map_sub, Subgroup.coe_inv, tower_action_apply_inv_apply, X.v.map_sub]
    exact h a o
theorem towerInertiaGroup_normal : (towerInertiaGroup X).Normal := ⟨fun i h d a o => by
  have := h (X.T.af d.1⁻¹ a) ((d⁻¹.2 a).trans_le o)
  rwa [← d.2, map_sub, tower_action_apply_inv_apply, ← tower_action_mul_apply₂, ← tower_action_mul_apply₂] at this⟩
theorem towerInertiaGroup_apply_mem_iff {W} (w : IsSpecialFibrePoint₂ p X.v W) {i} (h : i ∈ towerInertiaGroup X) (a) : X.T.af i a ∈ W ↔ a ∈ W :=
  ⟨fun o => by simpa using sub_mem o (w.2.1 _ (h a ((i.2 a).ge.trans (w.1 _ o)))), fun o => by simpa using add_mem (w.2.1 _ (h a (w.1 _ o))) o⟩
theorem exists_point_stabilizer_not_mem_openNormal (tg : InertiaProPTameLayersGood) (za : VanishingCycleExists) (zr : UnramifiedCoveringsAreTameLayers) {U l} (wl : X.IsRamifiedLayerDegreeP U) (hl : l.Prime) (ne : l ≠ p) :
    ∃ (N : Subgroup U.toSubgroup) (W : _) (d : U.toSubgroup), IsOpenNormalOfPrimePowerIndex l N ∧ IsSpecialFibrePoint₂ p X.v W ∧ (∀ a, X.T.af d a ∈ W ↔ a ∈ W) ∧ d ∉ N := by
  obtain ⟨z, z1, -, z2, z3⟩ := za p X U l wl hl ne
  obtain ⟨-, N, ⟨n1, n2, e, n3⟩, z3, -⟩ := z3 _ rfl
  by_contra! H
  replace H := fun W d => H N W d ⟨n1, n2, e, n3⟩
  have := towerInertiaGroup_normal X
  let A := U.toSubgroup.subgroupOf (towerDecompositionGroup X)
  let g : A →* U.toSubgroup := ((towerDecompositionGroup X).subtype.comp A.subtype).codRestrict _ fun a => a.2
  have op : IsOpen (N.map U.toSubgroup.subtype : Set X.P) := U.isOpen.isOpenMap_subtype_val _ n1
  have dec : ∀ d, ∃ a : A, a.1⁻¹ * d ∈ towerInertiaGroup X := fun d => by
    obtain ⟨i, i1, i2⟩ := Set.not_subset.1 wl.2
    obtain ⟨n, hn⟩ := mem_powers_of_prime_card (G := X.P ⧸ U.toSubgroup) wl.1 (g := i) (g' := d.1) fun q => i2 ((QuotientGroup.eq_one_iff i).1 q)
    refine ⟨⟨d * (⟨i, mem_De_of_mem_In X i1⟩ ^ n)⁻¹, (QuotientGroup.eq_one_iff (d.1 * (i ^ n)⁻¹)).1 (by simp [← hn])⟩, ?_⟩
    simpa using pow_mem (show ⟨i, mem_De_of_mem_In X i1⟩ ∈ towerInertiaGroup X from i1) n
  obtain ⟨O, o1, o2, o3, o4⟩ := exists_normal_subgroup_index_dvd_inter_eq (towerInertiaGroup X) A (N.comap g) dec fun a o => by
    obtain ⟨k, b, b1, b2⟩ := (((tg p X).1 _ o).eventually (op.mem_nhds (one_mem _))).exists
    obtain rfl : b = g a ^ p ^ k := Subtype.ext b2
    refine (QuotientGroup.eq_one_iff (g a)).1 (orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes (((Nat.coprime_primes hl hp.out).2 ne).pow e k) ?_ ?_))
    · exact n3 ▸ orderOf_dvd_natCard _
    · exact orderOf_dvd_of_pow_eq_one ((QuotientGroup.eq_one_iff _).2 b1)
  refine z3 ((o4 ⟨⟨z, z1⟩, z.2⟩).1 (zr p X l _ O ⟨z, z1⟩ hl ne rfl ⟨?_, o1, ?_⟩ (fun W d w k => ?_) z2))
  · exact Subgroup.isOpen_mono (H₁ := (N.map U.toSubgroup.subtype).subgroupOf _) (fun d ⟨b, b1, b2⟩ => (o4 ⟨d, show d.1 ∈ U.toSubgroup from (show b.1 = d.1 from b2) ▸ b.2⟩).2 (by
      have q : ∀ a, (g a).1 = b.1 → g a ∈ N := fun a o => by rw [Subtype.ext o]; exact b1
      exact q _ b2.symm)) (op.preimage continuous_subtype_val)
  · rw [Subgroup.index_comap] at o2
    exact ((Nat.dvd_prime_pow hl).1 (n3 ▸ o2.trans (N.relIndex_dvd_index_of_normal _))).imp fun _ => And.right
  · obtain ⟨a, o⟩ := dec d
    refine (mul_mem_cancel_left (inv_mem ((o4 a).2 (H W (g a) w fun x => ?_)))).1 (o3 o)
    rw [← towerInertiaGroup_apply_mem_iff X w (inv_mem o) x, ← k (X.T.af (a.1⁻¹ * d)⁻¹.1 x), ← tower_action_mul_apply₂]
    simp
    rfl
theorem ramifiedPointExists_of_vanishingCycleExists (zd : PointsHaveParameterAndValues) (km : TowerLayersStatement) (tg : InertiaProPTameLayersGood) (za : VanishingCycleExists) (zr : UnramifiedCoveringsAreTameLayers) : RamifiedPointExists := fun p hp X U l wl hl ne => by
  obtain ⟨N, W, d, ⟨n1, n2, e, n3⟩, w, k, dn⟩ := exists_point_stabilizer_not_mem_openNormal X tg za zr wl hl ne
  let C := Subgroup.zpowers (QuotientGroup.mk' N d)
  have le : N ≤ C.comap (QuotientGroup.mk' N) := fun x o => by
    rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).2 o]
    exact one_mem C
  have oc := Subgroup.isOpen_mono le n1
  let O : OpenSubgroup X.P := ⟨(C.comap (QuotientGroup.mk' N)).map U.toSubgroup.subtype, U.isOpen.isOpenMap_subtype_val _ oc⟩
  have ou : O.toSubgroup ≤ U.toSubgroup := Subgroup.map_subtype_le _
  let f : O.toSubgroup →* C := ((QuotientGroup.mk' N).comp (Subgroup.inclusion ou)).codRestrict C fun ⟨_, x, o, rfl⟩ => o
  have fc : IsLocallyConstant f := by
    have := QuotientGroup.discreteTopology n1
    exact .desc _ Subtype.val ((IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk.comp (continuous_inclusion ou))) Subtype.val_injective
  have : Finite (U.toSubgroup ⧸ N) := Nat.finite_of_card_ne_zero (n3.trans_ne (pow_ne_zero _ hl.ne_zero))
  let d' : O.toSubgroup := ⟨d, d, Subgroup.mem_zpowers _, rfl⟩
  let : CommGroup C := IsCyclic.commGroup
  have : NeZero (Monoid.exponent C : Qb p) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity C (Qb p) (a := f d') fun q => dn ((QuotientGroup.eq_one_iff d).1 (congrArg Subtype.val q))
  have ex : ∀ x, φ.comp f x ^ l ^ e = 1 := fun x => by
    rw [MonoidHom.comp_apply, ← map_pow, show f x ^ l ^ e = 1 from Subtype.ext (n3 ▸ pow_card_eq_one'), map_one]
  obtain ⟨k1, k2, -, -, -, k3, -, k4⟩ := km p X O _ rfl
  obtain ⟨r, s, un, hs⟩ := zd p _ _ _ k1 k2 W w
  obtain ⟨a, b, sf⟩ := X.sq.2 O l hl
  refine ⟨O, W, s, e, ou, ⟨N, ⟨n1, n2, e, n3⟩, fun x o => ⟨x, le o, rfl⟩⟩, w, un, fun j => ?_⟩
  obtain ⟨t, t1, t2⟩ := exists_locallyConstant_character_root hl sf (φ.comp f) (fc.comp φ) ex j
  obtain ⟨y, y0, hy⟩ := k4 t t1
  have ex' : ∀ x, ((φ.comp f x).1 : Qb p) ^ l ^ e = 1 := fun x => congrArg Units.val (ex x)
  have h1 : ∀ x : O.toSubgroup, X.T.af x (y ^ l ^ j) = (φ.comp f x).1 • y ^ l ^ j := fun x => by rw [map_pow, hy, smul_pow, t2]
  have h2 : (y ^ l ^ j) ^ l ^ e ∈ fx (Qb p) X.T.af O := (k3 _).2 fun x o => by rw [map_pow, h1 ⟨x, o⟩, smul_pow, ex', one_smul]
  obtain ⟨c, n, hn⟩ := hs _ h2 (by positivity)
  refine ⟨y ^ l ^ e, n, c, pow_right_comm y _ _ ▸ h2, pow_right_comm y _ _ ▸ hn, ?_⟩
  rintro ⟨m, rfl⟩
  obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (pow_pos hl.pos e)
  have s0 : W.valuation s ≠ 0 := fun q => (value_prime_lt_one_and_ne_zero X).2 (by
    simpa [q] using un.2.2 p (natCast_mem _ p) ((valuation_lt_one_iff_eq_zero_or_inv_notMem _ _).2 (.inr fun o => (value_prime_lt_one_and_ne_zero X).1.not_ge (by
      simpa [inv_le_one₀ (X.v.pos (value_prime_lt_one_and_ne_zero X).2)] using w.1 _ o))))
  have kc : ∀ c : Qb p, X.T.af d (algebraMap _ _ c) = algebraMap _ _ c := fun c => (k3 _).1 (algebraMap_mem _ c) d d'.2
  have u1 : W.valuation (c • y ^ l ^ j / s ^ m) = 1 := (pow_eq_one_iff_left (pow_ne_zero e hl.ne_zero)).1 (by
    rw [map_div₀, div_pow, ← map_pow, smul_pow, hn, map_zpow₀, ← zpow_natCast, ← zpow_mul, mul_comm m, Nat.cast_pow, div_self (zpow_ne_zero _ s0)])
  obtain ⟨c', hc⟩ := r _ ((W.valuation_le_one_iff _).1 u1.le)
  refine hφ (Units.ext (root_of_unity_eigenvalue_eq_one_of_valuation w (X.T.af d) k kc hc u1 ?_ (ex' d') fun o => ne ((Nat.prime_dvd_prime_iff_eq hp.out hl).1 (hp.out.dvd_of_dvd_pow o)).symm))
  rw [map_div₀, map_zpow₀, (k3 _).1 un.1 d d'.2, Algebra.smul_def, map_mul, kc, h1 d', mul_smul_comm, smul_div_assoc]
  rfl
end ProPGrothendieck.MotivicMarkedExtensions.T1.Z
