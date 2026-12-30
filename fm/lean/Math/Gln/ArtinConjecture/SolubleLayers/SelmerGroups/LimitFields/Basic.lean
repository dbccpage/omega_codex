import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Defs
noncomputable section
namespace ArtinSoluble
open Filter Topology Pointwise
variable {p : ℕ} {K L : Subgroup (𝔾 p)} {S T : Set (Place p)} {w v : Place p} {g x φ τ : 𝔾 p}

theorem toAbsGaloisRat_surjective : Function.Surjective (toAbsoluteGalois p) := fun g => ⟨_, toAbsGaloisRat_ofAbsGaloisRat g⟩
theorem exists_pow_mem_of_toAbsGaloisRat_eq_one (h : toAbsoluteGalois p g = 1) (K : LimitField p) : ∃ n : ℕ, g ^ p ^ n ∈ K := by
  obtain ⟨M, hM⟩ := GaloisSeq.exists_field_subset K.mem_nhds_one
  obtain ⟨B, hB⟩ := M.bdd_index
  obtain ⟨N, o, hN⟩ := M.pro_p
  obtain ⟨s, h1, h2⟩ := LimitField.exists_ofSeq
    (M.field ⊓ OpenSubgroup.comap (toAbsoluteGalois p).toMonoidHom (toAbsoluteGalois p).continuous ⟨N, o⟩) g
  have h3 : toAbsoluteGalois p (g⁻¹ * ofSeq p s) ∈ N := h2
  rw [map_mul, map_inv, h, inv_one, one_mul, toAbsGaloisRat_ofSeq] at h3
  have : ∀ᶠ k in atTop, ∀ d ∈ Finset.Iic B, (∃ n, d ∣ p ^ n) → d ∣ p ^ k :=
    (eventually_all_finset _).2 fun d _ => eventually_imp_distrib_left.2 fun ⟨n, hn⟩ =>
      (eventually_ge_atTop n).mono fun k hk => hn.trans (pow_dvd_pow _ hk)
  obtain ⟨k, hk⟩ := this.exists
  refine ⟨k, hM (show _ ∈ M.field.toSubgroup from ?_)⟩
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, (QuotientGroup.eq (s := M.field.toSubgroup)).2 h1,
    ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, ← map_pow]
  refine (M.ofSeq_mem_field _).2 (((tendsto_ultralimit s).eventually_mem (o.mem_nhds h3)).mono fun m hm => ?_)
  have := (M.U m).quotient_finite_of_isOpen (M.isOpen m)
  have e : ∀ n, orderOf (s m : GQ ⧸ M.U m) ∣ n ↔ s m ^ n ∈ M.U m := fun n => by
    rw [orderOf_dvd_iff_pow_eq_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  exact (e _).1 (hk _ (Finset.mem_Iic.2 (orderOf_le_card.trans (hB m))) ((hN m _ hm).imp fun n => (e _).2))
theorem complexConjugation_sq₂ : complexConjugation p * complexConjugation p = 1 := by
  have : Qb.conj * Qb.conj = 1 := AlgEquiv.ext fun x => Qb.toC.injective (by simp [Qb.toComplex_conj])
  rw [complexConjugation, ← map_mul, this, map_one]
theorem eps_complexConjugation [Fact p.Prime] : eps p (complexConjugation p) = -1 := by
  show cyclotomicCharacter Qb p (toAbsoluteGalois p (ofAbsGaloisRat p Qb.conj)).toRingEquiv = -1
  rw [toAbsGaloisRat_ofAbsGaloisRat]
  refine Units.ext (PadicInt.ext_of_toZModPow.1 fun n => ?_)
  have hz := Qb.zeta_prim (p ^ n)
  have e : Qb.conj (Qb.zeta (p ^ n)) = _ := cyclotomicCharacter.spec p Qb.conj.toRingEquiv _ hz.pow_eq_one
  have : Qb.conj (Qb.zeta (p ^ n)) * Qb.zeta (p ^ n) = Qb.zeta (p ^ n) ^ 0 := Qb.toC.injective (by
    rw [map_mul, Qb.toComplex_conj, Complex.conj_mul', (hz.map_of_injective Qb.toC.injective).norm'_eq_one (NeZero.ne _)]; simp)
  rw [e, ← pow_succ, Qb.zeta_pow_eq_iff] at this
  simpa [eq_neg_iff_add_eq_zero] using this
@[simp] theorem mem_epsKer [Fact p.Prime] : g ∈ epsKer p ↔ eps p g = 1 := Iff.rfl
instance [Fact p.Prime] : (epsKer p).Normal := MonoidHom.normal_ker _
@[simp] theorem LimitField.mem_conj {K : LimitField p} : x ∈ K.conj g ↔ g⁻¹ * x * g ∈ K := by
  show g⁻¹ * x * g⁻¹⁻¹ ∈ K ↔ _; rw [inv_inv]
theorem LimitField.exists_normal_le (K : LimitField p) : ∃ L : LimitField p, L ≤ K ∧ L.toSubgroup.Normal := 
  let ⟨M, h⟩ := GaloisSeq.exists_field_subset K.mem_nhds_one; ⟨M.field, h, inferInstance⟩
theorem TotallyComplex.mono (h : TotallyComplex K) (hL : L ≤ K) : TotallyComplex L := fun g hg => h g (hL hg)

namespace Place
theorem mem_D : g ∈ w.D ↔ g • w = w := Iff.rfl
theorem isClosed_D (w : Place p) : IsClosed (w.D : Set (𝔾 p)) := by
  obtain ⟨g, v, rfl⟩ := w.exists_eq_smul_ofSeq
  have : ((g • Place.ofSeq p v).D : Set (𝔾 p)) = (fun x => g⁻¹ * x * g) ⁻¹' (Place.ofSeq p v).D := Set.ext fun _ => Aux.mem_D_smul
  rw [this, D_ofSeq]; exact (isClosed_limSub _).preimage (by fun_prop)
theorem isClosed_I (w : Place p) : IsClosed (w.I : Set (𝔾 p)) := by
  unfold I; exact (isClosed_limSub _).preimage (IsTopologicalGroup.continuous_conj _)
theorem I_le_D (w : Place p) : w.I ≤ w.D := by
  obtain ⟨g, v, rfl⟩ := w.exists_eq_smul_ofSeq
  intro x hx
  rw [Aux.mem_D_smul, D_ofSeq]
  exact limSub_mono (.of_forall fun m => (v m).I_le_D) (Aux.mem_I.1 hx)
theorem mem_D_smul : x ∈ (g • w).D ↔ g⁻¹ * x * g ∈ w.D := Aux.mem_D_smul
theorem mem_I_smul : x ∈ (g • w).I ↔ g⁻¹ * x * g ∈ w.I := Aux.mem_I_smul
@[simp] theorem conj_mem_D_smul : g * x * g⁻¹ ∈ (g • w).D ↔ x ∈ w.D := by simp [mem_D_smul, mul_assoc]
@[simp] theorem conj_mem_I_smul : g * x * g⁻¹ ∈ (g • w).I ↔ x ∈ w.I := by simp [mem_I_smul, mul_assoc]
theorem conj_mem_I (hg : g ∈ w.D) (hx : x ∈ w.I) : g * x * g⁻¹ ∈ w.I := by
  rwa [← conj_mem_I_smul (g := g), mem_D.1 hg] at hx
@[simp] theorem char_smul (g : 𝔾 p) (w : Place p) : (g • w).char = w.char := Aux.char_smul g w
theorem char_eq_iff : w.char = v.char ↔ ∃ g : 𝔾 p, g • w = v := by
  refine ⟨fun h => ?_, fun ⟨g, e⟩ => by simp [← e]⟩
  obtain ⟨a, u, rfl⟩ := w.exists_eq_smul_ofSeq
  obtain ⟨b, u', rfl⟩ := v.exists_eq_smul_ofSeq
  rw [Aux.char_eq, Aux.char_eq, Germ.coe_eq] at h
  obtain ⟨s, hs⟩ := (h.mono fun m hm => QPlace.exists_smul_eq hm).choice
  exact ⟨b * ofSeq p s * a⁻¹, by rw [mul_smul, inv_smul_smul, mul_smul, ofSeq_smul, Place.ofSeq_congr hs]⟩
@[simp] theorem isMoving_smul : (g • w).IsMoving ↔ w.IsMoving := by simp [IsMoving, IsFixed]
@[simp] theorem smul_mem_pPlaces : g • w ∈ pPlaces p ↔ w ∈ pPlaces p := by simp [pPlaces]
theorem IsMoving.not_mem_pPlaces (h : w.IsMoving) : w ∉ pPlaces p := fun h' => h ⟨p, h'⟩
theorem mem_prime_self (K : Subgroup (𝔾 p)) (w : Place p) : w ∈ w.prime K := ⟨1, one_mem _, one_smul _ _⟩
theorem prime_eq_of_mem (h : v ∈ w.prime K) : v.prime K = w.prime K := by
  obtain ⟨g, hg, rfl⟩ := h
  exact Set.ext fun u => ⟨fun ⟨a, ha, e⟩ => ⟨a * g, mul_mem ha hg, by rwa [mul_smul]⟩,
    fun ⟨a, ha, e⟩ => ⟨a * g⁻¹, mul_mem ha (inv_mem hg), by rwa [mul_smul, inv_smul_smul]⟩⟩
theorem isPrimeSet_prime (K : Subgroup (𝔾 p)) (w : Place p) : IsPrimeSet K (w.prime K) := 
  ⟨fun g hg _ ⟨a, ha, e⟩ => ⟨g * a, mul_mem hg ha, by rw [mul_smul, e]⟩,
    (Set.finite_singleton w.char).subset (by rintro _ ⟨_, ⟨a, -, rfl⟩, rfl⟩; simp)⟩

namespace Aux
variable {a b c a' b' : 𝔾 p} {H : Subgroup (𝔾 p)}
theorem tr (h : a⁻¹ * b ∈ H) (h' : b⁻¹ * c ∈ H) : a⁻¹ * c ∈ H := by simpa [mul_assoc] using mul_mem h h'
theorem sy (h : a⁻¹ * b ∈ H) : b⁻¹ * a ∈ H := by simpa using inv_mem h
theorem mem (h : a ∈ H) (h' : a⁻¹ * b ∈ H) : b ∈ H := by simpa using mul_mem h h'
theorem mul_congr (h : a⁻¹ * a' ∈ w.I) (hb : b ∈ w.D) (h' : b⁻¹ * b' ∈ w.I) : (a * b)⁻¹ * (a' * b') ∈ w.I := by
  simpa [mul_assoc] using mul_mem (conj_mem_I (inv_mem hb) h) h'
theorem pow_congr (ha : a ∈ w.D) (h : a⁻¹ * b ∈ w.I) (n : ℕ) : (a ^ n)⁻¹ * b ^ n ∈ w.I := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ]; exact mul_congr ih ha h
theorem exists_frob (w : Place p) : ∃ φ, w.IsFrobQ φ := by
  obtain ⟨g, v, e⟩ := w.exists_eq_smul_ofSeq
  choose s hs using fun m => (v m).exists_isFrob
  exact ⟨g * ofSeq p s * g⁻¹, g, v, s, e, hs, by rw [inv_mul_cancel]; exact one_mem _⟩
theorem seq_mem_D {v : ℕ → QPlace} {s : ℕ → GQ} (hs : ∀ m, (v m).IsFrob (s m)) : ofSeq p s ∈ (Place.ofSeq p v).D := by
  rw [D_ofSeq]; exact ofSeq_mem_limSub (.of_forall fun m => (hs m).mem_D)
theorem frob_mem (h : w.IsFrobQ φ) : φ ∈ w.D := by
  obtain ⟨g, v, s, rfl, hs, h⟩ := h
  exact mem (conj_mem_D_smul.2 (seq_mem_D hs)) (I_le_D _ h)
theorem approx (h : w.IsFrobQ φ) (hx : x ∈ w.D) (K : LimitField p) :
    ∃ (j : ℕ) (y : 𝔾 p), (φ ^ j)⁻¹ * y ∈ w.I ∧ x⁻¹ * y ∈ K.toSubgroup := by
  obtain ⟨g, v, s, rfl, hs, h⟩ := h
  obtain ⟨M, hM⟩ := GaloisSeq.exists_field_subset K.mem_nhds_one
  obtain ⟨B, hB⟩ := M.bdd_index
  rw [mem_D_smul, D_ofSeq] at hx
  obtain ⟨t, ht, e⟩ := exists_ofSeq_of_mem_limSub hx M.field
  have : ∀ m, ∃ j : Fin B, ∃ i ∈ (v m).I, (t m : GQ ⧸ M.U m) = (s m : GQ ⧸ M.U m) ^ j.1 * i := fun m => by
    obtain ⟨j, i, hi, e⟩ := (hs m).generates (M.isOpen m) (ht m)
    have := (M.U m).quotient_finite_of_isOpen (M.isOpen m)
    exact ⟨⟨j % Nat.card (GQ ⧸ M.U m), (Nat.mod_lt _ Nat.card_pos).trans_le (hB m)⟩, i, hi, by simpa using e⟩
  choose j i hi hj using this
  have e2 : ofSeq p (t⁻¹ * (s ^ (ulim j).1 * i)) ∈ M.field := (M.ofSeq_mem_field _).2 <|
    (eventually_apply_ultralimit (.of_discrete Fin.val) j).mono fun m hm => by
      rw [← hm]; exact (QuotientGroup.eq (a := t m) (b := s m ^ (j m).1 * i m)).1 (hj m)
  refine ⟨(ulim j).1, g * (ofSeq p s ^ (ulim j).1 * ofSeq p i) * g⁻¹,
    tr (sy (pow_congr (conj_mem_D_smul.2 (seq_mem_D hs)) h _)) ?_, hM ?_⟩
  · rw [mem_I, conj_pow]
    simpa [mul_assoc] using ofSeq_mem_limSub (p := p) (U := fun m => (v m).I) (.of_forall hi)
  · simpa [mul_assoc] using Subgroup.Normal.conj_mem inferInstance _ (M.field.toSubgroup.mul_mem e e2) g
theorem comm (hg : g ∈ w.D) (hx : x ∈ w.D) : g * x * g⁻¹ * x⁻¹ ∈ w.I := by
  obtain ⟨φ, h⟩ := exists_frob w
  have key : ∀ x ∈ w.D, x ∈ closure {y | ∃ j : ℕ, (φ ^ j)⁻¹ * y ∈ w.I} := fun x hx =>
    mem_of_forall_galoisSeq isClosed_closure fun M =>
      let ⟨j, y, h1, h2⟩ := approx h hx M.field; ⟨y, subset_closure ⟨j, h1⟩, h2⟩
  have := map_mem_closure₂ (f := fun a b : 𝔾 p => (b * a)⁻¹ * (a * b)) (u := w.I) (by fun_prop)
    (key _ (inv_mem hg)) (key _ (inv_mem hx)) fun a ⟨j, ha⟩ b ⟨k, hb⟩ =>
      tr (sy (mul_congr hb (pow_mem (frob_mem h) _) ha))
        (by rw [pow_mul_comm]; exact mul_congr ha (pow_mem (frob_mem h) _) hb)
  simpa [w.isClosed_I.closure_eq, mul_assoc] using this
theorem frob_iff (h : w.IsFrobQ φ) : w.IsFrobQ x ↔ φ⁻¹ * x ∈ w.I := by
  obtain ⟨g, v, s, rfl, hs, h⟩ := h
  refine ⟨fun ⟨g', v', s', e, hs', h'⟩ => tr (sy h) (tr ?_ h'), fun h' => ⟨g, v, s, rfl, hs, tr h h'⟩⟩
  obtain ⟨t, ht, hd⟩ := eq_iff.1 e
  dsimp only at ht hd
  rw [← D_ofSeq] at hd
  have : ofSeq p (s⁻¹ * (t⁻¹ * s' * t⁻¹⁻¹)) ∈ (Place.ofSeq p v).I := by
    rw [I_ofSeq]
    exact ofSeq_mem_limSub ((inv ht).mono fun m hm => (hs m).isFrob_iff.1 (by rw [← hm]; exact (hs' m).smul _))
  rw [Place.mem_I_smul]
  simpa [mul_assoc] using mul_mem (comm (inv_mem (seq_mem_D hs)) hd) (conj_mem_I hd this)
theorem cyclic {A J : Subgroup (𝔾 p)} (hφ : φ ∈ A) (hc : ∀ a ∈ A, ∀ b ∈ A, a * b * a⁻¹ * b⁻¹ ∈ J)
    (hg : ∀ g ∈ A, ∃ j : ℕ, (φ ^ j)⁻¹ * g ∈ J) (n : ℕ) : φ ^ n ∈ J ↔ J.relIndex A ∣ n := by
  have : (J.subgroupOf A).Normal := ⟨fun b hb a => by
    simpa [Subgroup.mem_subgroupOf] using J.mul_mem (hc a a.2 b b.2) hb⟩
  have e : orderOf ((⟨φ, hφ⟩ : A) : A ⧸ J.subgroupOf A) = J.relIndex A := by
    refine orderOf_eq_card_of_forall_mem_zpowers fun x => ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨j, hj⟩ := hg g g.2
    rw [← (QuotientGroup.eq (s := J.subgroupOf A) (a := ⟨φ, hφ⟩ ^ j) (b := g)).2 hj, QuotientGroup.mk_pow]
    exact Subgroup.npow_mem_zpowers _ _
  rw [← e, orderOf_dvd_iff_pow_eq_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; rfl
theorem resDeg_dvd_iff (h : w.IsFrobQ φ) (K : LimitField p) (n : ℕ) :
    w.resDeg K ∣ n ↔ ∃ y ∈ K.toSubgroup, (φ ^ n)⁻¹ * y ∈ w.I := by
  have hD : ∀ {j : ℕ} {y}, (φ ^ j)⁻¹ * y ∈ w.I → y ∈ w.D := fun h' => mem (pow_mem (frob_mem h) _) (I_le_D _ h')
  rw [resDeg, ← cyclic (frob_mem h) (fun a ha b hb => Subgroup.mem_sup_right (comm ha hb))]
  · constructor
    · intro hn
      rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right] at hn
      · obtain ⟨y, hy, i, hi, e⟩ := hn
        exact ⟨y, hy.2, by rw [← e]; simpa using hi⟩
      · intro d hd
        refine Subgroup.mem_normalizer_iff.2 fun x => ?_
        rw [← conj_mem_I_smul (g := d), mem_D.1 hd.1]
    · rintro ⟨y, hy, e⟩
      exact mem (a := y) (Subgroup.mem_sup_left ⟨hD e, hy⟩) (Subgroup.mem_sup_right (sy e))
  · intro g hg
    obtain ⟨j, y, h1, h2⟩ := approx h hg K
    exact ⟨j, tr (Subgroup.mem_sup_right h1) (Subgroup.mem_sup_left ⟨w.D.mul_mem (inv_mem (hD h1)) hg, sy h2⟩)⟩
theorem approxK {K : LimitField p} (h : w.IsFrob K φ) (hx : x ∈ w.D ⊓ K) (M : LimitField p) :
    ∃ (j : ℕ) (y : 𝔾 p), (φ ^ j)⁻¹ * y ∈ w.I ⊓ K ∧ x⁻¹ * y ∈ M.toSubgroup := by
  obtain ⟨hK, φ₀, h0, e⟩ := h
  obtain ⟨j, y, h1, h2⟩ := approx h0 hx.1 (K ⊓ M)
  have hy : y ∈ K.toSubgroup := mem hx.2 h2.1
  obtain ⟨k, rfl⟩ := (resDeg_dvd_iff h0 K j).2 ⟨y, hy, h1⟩
  rw [pow_mul] at h1
  exact ⟨k, y, Subgroup.mem_inf.2 ⟨tr (sy (pow_congr (pow_mem (frob_mem h0) _) e k)) h1,
    mul_mem (inv_mem (pow_mem hK _)) hy⟩, h2.2⟩
theorem eq_map (hg : ∀ x, g * x * g⁻¹ ∈ L ↔ x ∈ K) : L = K.map (MulAut.conj g).toMonoidHom := by
  ext x; rw [Subgroup.mem_map_equiv, ← hg]; simp [mul_assoc]
theorem resDeg_conj (hg : ∀ x, g * x * g⁻¹ ∈ L ↔ x ∈ K) : (g • w).resDeg L = w.resDeg K := by
  have hi : Function.Injective (MulAut.conj g).toMonoidHom := (MulAut.conj g).injective
  rw [resDeg, eq_map hg, eq_map fun x => conj_mem_D_smul (g := g) (w := w) (x := x),
    eq_map fun x => conj_mem_I_smul (g := g) (w := w) (x := x), ← Subgroup.map_inf _ _ _ hi, ← Subgroup.map_sup,
    Subgroup.relIndex_map_map_of_injective _ _ hi, resDeg]
theorem conj_iff (hg : g ∈ K) (x : 𝔾 p) : g * x * g⁻¹ ∈ K ↔ x ∈ K := by
  rw [K.mul_mem_cancel_right (inv_mem hg), K.mul_mem_cancel_left hg]
theorem of_le (h : w.IsFrob K φ) (hx : w.IsFrob L x) (hL : L ≤ K) {k : ℕ} (hk : w.resDeg L = w.resDeg K * k) :
    (φ ^ k)⁻¹ * x ∈ w.I ⊓ K := by
  obtain ⟨hK, a, ha, e⟩ := h
  obtain ⟨hx, b, hb, e'⟩ := hx
  refine Subgroup.mem_inf.2 ⟨tr (sy (pow_congr (pow_mem (frob_mem ha) _) e k)) (tr ?_ e'),
    mul_mem (inv_mem (pow_mem hK _)) (hL hx)⟩
  rw [← pow_mul, hk]; exact pow_congr (frob_mem ha) ((frob_iff ha).1 hb) _
end Aux

theorem exists_isFrob (K : LimitField p) (w : Place p) : ∃ φ, w.IsFrob K φ := by
  obtain ⟨φ, h⟩ := Aux.exists_frob w
  obtain ⟨y, hy, e⟩ := (Aux.resDeg_dvd_iff h K _).1 dvd_rfl
  exact ⟨y, hy, φ, h, e⟩
theorem isFrob_top : w.IsFrob ⊤ φ ↔ w.IsFrobQ φ := by
  have : w.resDeg ⊤ = 1 := Subgroup.relIndex_eq_one.2 (by simp)
  simp only [IsFrob, this, pow_one]
  exact ⟨fun ⟨_, _, h, e⟩ => (Aux.frob_iff h).2 e, fun h => ⟨trivial, φ, h, by simp⟩⟩
theorem IsFrob.mem (h : w.IsFrob K φ) : φ ∈ K := h.1
theorem IsFrob.mem_D (h : w.IsFrob K φ) : φ ∈ w.D := by
  obtain ⟨-, a, ha, e⟩ := h
  exact Aux.mem (pow_mem (Aux.frob_mem ha) _) (I_le_D _ e)
theorem IsFrob.isFrob_iff (h : w.IsFrob K φ) : w.IsFrob K x ↔ φ⁻¹ * x ∈ w.I ⊓ K := 
  ⟨fun hx => by simpa using Aux.of_le h hx le_rfl (mul_one _).symm,
    fun hx => ⟨Aux.mem h.1 hx.2, h.2.imp fun _ e => ⟨e.1, Aux.tr e.2 hx.1⟩⟩⟩
theorem IsFrob.conj (h : w.IsFrob K φ) (hg : ∀ x, g * x * g⁻¹ ∈ L ↔ x ∈ K) :
    (g • w).IsFrob L (g * φ * g⁻¹) := by
  obtain ⟨hK, a, ⟨b, u, s, e1, hs, e2⟩, e⟩ := h
  refine ⟨(hg _).2 hK, g * a * g⁻¹, ⟨g * b, u, s, by rw [e1, mul_smul], hs, ?_⟩, ?_⟩
  · simpa [mem_I_smul, mul_assoc] using e2
  · rw [Aux.resDeg_conj hg, conj_pow]; simpa [mem_I_smul, mul_assoc] using e
theorem IsFrob.smul (h : w.IsFrob K φ) (hg : g ∈ K) : (g • w).IsFrob K (g * φ * g⁻¹) := h.conj (Aux.conj_iff hg)
theorem IsFrob.D_le {K : LimitField p} (h : w.IsFrob K φ) {H : Subgroup (𝔾 p)}
    (hH : IsClosed (H : Set (𝔾 p))) (hI : w.I ⊓ K ≤ H) (hφ : φ ∈ H) : w.D ⊓ K ≤ H := by
  refine fun x hx => mem_of_forall_galoisSeq hH fun M => ?_
  obtain ⟨j, y, h1, h2⟩ := Aux.approxK h hx M.field
  exact ⟨y, Aux.mem (pow_mem hφ j) (hI h1), h2⟩
theorem commutator_mem_I (hg : g ∈ w.D) (hx : x ∈ w.D) : g * x * g⁻¹ * x⁻¹ ∈ w.I := Aux.comm hg hx
theorem Split.isFrob_iff (h : w.Split K L) (hL : L ≤ K) : w.IsFrob L φ ↔ w.IsFrob K φ := by
  have : w.resDeg L = w.resDeg K := by
    rw [resDeg, le_antisymm (inf_le_inf_left w.D hL) (le_inf inf_le_left h), resDeg]
  exact ⟨fun a => ⟨hL a.1, this ▸ a.2⟩, fun a => ⟨h ⟨a.mem_D, a.1⟩, this ▸ a.2⟩⟩
theorem IsFrob.pow_mem_iff {K L : LimitField p} (h : w.IsFrob K φ) (hL : L ≤ K) (hu : w.Unram K L) (n : ℕ) :
    φ ^ n ∈ L ↔ L.toSubgroup.relIndex (w.D ⊓ K) ∣ n := by
  refine Aux.cyclic (A := w.D ⊓ K) (J := L) ⟨h.mem_D, h.1⟩ (fun a ha b hb => hu ⟨Aux.comm ha.1 hb.1,
    (mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)).2⟩) (fun g hg => ?_) n
  obtain ⟨j, y, h1, h2⟩ := Aux.approxK h hg L
  exact ⟨j, Aux.tr (hu h1) (Aux.sy h2)⟩
theorem resDeg_dvd (w : Place p) (hL : L ≤ K) : w.resDeg K ∣ w.resDeg L := 
  Subgroup.relIndex_dvd_of_le_left _ (sup_le_sup_right (inf_le_inf_left _ hL) _)
theorem Aux.frob_pow (h : w.IsFrob K φ) (f : ℕ) : ∃ a, w.IsFrobQ a ∧ (a ^ (w.resDeg K * f))⁻¹ * φ ^ f ∈ w.I := by
  obtain ⟨-, a, ha, e⟩ := h
  refine ⟨a, ha, ?_⟩
  rw [pow_mul]
  exact Aux.pow_congr (w.D.pow_mem (Aux.frob_mem ha) _) e f
theorem Aux.isFrob_pow (h : w.IsFrob K φ) {f : ℕ} (e : w.resDeg L = w.resDeg K * f) (hm : φ ^ f ∈ L) : w.IsFrob L (φ ^ f) := by
  refine ⟨hm, ?_⟩
  rw [e]; exact Aux.frob_pow h f
theorem Aux.resDeg_eq {K L : LimitField p} (h : w.IsFrob K φ) (hL : L.toSubgroup ≤ K.toSubgroup) (hu : w.Unram K L) {f : ℕ}
    (hf : ∀ n : ℕ, φ ^ n ∈ L.toSubgroup ↔ f ∣ n) : w.resDeg L = w.resDeg K * f := by
  obtain ⟨a, ha, e⟩ := Aux.frob_pow h f
  obtain ⟨k, hk⟩ := w.resDeg_dvd hL
  obtain ⟨ψ, hψ⟩ := exists_isFrob L w
  refine Nat.dvd_antisymm ((Aux.resDeg_dvd_iff ha L _).2 ⟨φ ^ f, (hf f).2 dvd_rfl, e⟩) ?_
  rw [hk]
  exact mul_dvd_mul_left _ ((hf k).1 (Aux.mem hψ.1 (Aux.sy (hu (Aux.of_le h hψ hL hk)))))
theorem IsFrob.pow {K L : LimitField p} (h : w.IsFrob K φ) (hL : L ≤ K) (hu : w.Unram K L) :
    w.IsFrob L (φ ^ L.toSubgroup.relIndex (w.D ⊓ K)) := by
  exact Aux.isFrob_pow h (Aux.resDeg_eq h hL hu (h.pow_mem_iff hL hu)) ((h.pow_mem_iff hL hu _).2 dvd_rfl)
theorem resDeg_pos (K : LimitField p) (w : Place p) : 0 < w.resDeg K := by
  obtain ⟨φ, h⟩ := Aux.exists_frob w
  obtain ⟨n, h0, -, hn⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := K.toSubgroup) Subgroup.FiniteIndex.index_ne_zero φ
  exact Nat.pos_of_dvd_of_pos ((Aux.resDeg_dvd_iff h K n).2 ⟨_, hn, by simp⟩) h0
theorem IsFrob.of_le (h : w.IsFrob K φ) (hx : w.IsFrob L x) (hL : L ≤ K) :
    (φ ^ (w.resDeg L / w.resDeg K))⁻¹ * x ∈ w.I ⊓ K := Aux.of_le h hx hL (Nat.mul_div_cancel' (w.resDeg_dvd hL)).symm

variable [Fact p.Prime]
@[simp] theorem tame_smul (g : 𝔾 p) (w : Place p) : (g • w).tame = w.tame := by simp [tame]
theorem continuous_tame (w : Place p) : Continuous w.tame := by
  obtain ⟨g, v, rfl⟩ := w.exists_eq_smul_ofSeq
  rw [Aux.tame_eq]; exact (Qb.limFun_kummer_spec _ fun m => (v m).char_prime).1
theorem tame_mul (w : Place p) (g x : 𝔾 p) : w.tame (g * x) = w.tame g + eps p g * w.tame x := by
  have hc := w.continuous_tame
  have he : Continuous fun g => (eps p g : ℤ_[p]) := Units.continuous_val.comp (map_continuous (eps p))
  refine (denseRange_ofSeq p).induction_on₂ (p := fun g x => w.tame (g * x) = w.tame g + eps p g * w.tame x)
    (isClosed_eq (by fun_prop) (hc.fst'.add (he.fst'.mul hc.snd'))) (fun s t => ?_) g x
  obtain ⟨a, v, rfl⟩ := w.exists_eq_smul_ofSeq
  have e : eps p (ofSeq p s) = cyclotomicCharacter Qb p (ulim s).toRingEquiv := by rw [← toAbsGaloisRat_ofSeq (p := p)]; rfl
  simp only [tame_smul, ← map_mul, tame_ofSeq, Pi.mul_apply, Qb.kummer_mul (QPlace.char_prime _).ne_zero, e]
  exact ulim_eq_of_tendsto ((tendsto_ultralimit _).add (Tendsto.mul
    (((Units.continuous_val.comp (cyclotomicCharacter.continuous p ℚ Qb)).tendsto _).comp (tendsto_ultralimit s)) (tendsto_ultralimit _)))
theorem tame_conj (w : Place p) (g : 𝔾 p) (hx : eps p x = 1) : w.tame (g * x * g⁻¹) = eps p g * w.tame x := by
  have h := w.tame_mul (g * x * g⁻¹) g
  rw [inv_mul_cancel_right, w.tame_mul g x, show eps p (g * x * g⁻¹) = 1 by simp [hx], Units.val_one] at h
  linear_combination -h
theorem IsDeep.mono (h : w.IsDeep K) (hL : L ≤ K) : w.IsDeep L := ⟨h.1, (inf_le_inf_left _ hL).trans h.2⟩
theorem IsDeep.conj (h : w.IsDeep K) (hg : ∀ x, g * x * g⁻¹ ∈ L ↔ x ∈ K) : (g • w).IsDeep L := 
  ⟨isMoving_smul.2 h.1, fun x hx => by
    simpa using h.2 (Subgroup.mem_inf.2 ⟨mem_D_smul.1 hx.1, (hg _).1 (by simpa [mul_assoc] using hx.2)⟩)⟩
theorem IsDeep.smul (h : w.IsDeep K) (hg : g ∈ K) : (g • w).IsDeep K := h.conj (Aux.conj_iff hg)
end Place

theorem IsStable.smul_mem_iff (h : IsStable K S) (hg : g ∈ K) : g • w ∈ S ↔ w ∈ S := 
  ⟨fun hw => by simpa using h _ (inv_mem hg) _ hw, h g hg w⟩
theorem IsStable.mono (h : IsStable K S) (hL : L ≤ K) : IsStable L S := fun g hg => h g (hL hg)
theorem IsPrimeSet.mono (h : IsPrimeSet K S) (hL : L ≤ K) : IsPrimeSet L S := ⟨h.1.mono hL, h.2⟩
theorem IsLevel.mono (h : IsLevel K S) (hL : L ≤ K) : IsLevel L S := ⟨h.1.mono hL, h.2⟩
theorem isPrimeSet_empty (K : Subgroup (𝔾 p)) : IsPrimeSet K ∅ := ⟨fun _ _ _ h => h, by simp⟩
theorem IsPrimeSet.union (h : IsPrimeSet K S) (h' : IsPrimeSet K T) : IsPrimeSet K (S ∪ T) := 
  ⟨fun g hg w => Or.imp (h.1 g hg w) (h'.1 g hg w), by rw [Set.image_union]; exact h.2.union h'.2⟩
theorem IsPrimeSet.diff (h : IsPrimeSet K S) (h' : IsStable K T) : IsPrimeSet K (S \ T) := 
  ⟨fun g hg w hw => ⟨h.1 g hg w hw.1, mt (h'.smul_mem_iff hg).1 hw.2⟩, h.2.subset (Set.image_mono fun _ h => h.1)⟩
theorem IsLevel.union (h : IsLevel K S) (h' : IsPrimeSet K T) : IsLevel K (S ∪ T) := ⟨h.1.union h', fun _ hw => .inl (h.2 hw)⟩
theorem isLevel_pPlaces (K : Subgroup (𝔾 p)) : IsLevel K (pPlaces p) := 
  ⟨⟨fun _ _ _ => Place.smul_mem_pPlaces.2, (Set.finite_singleton (Germ.const p)).subset (by rintro _ ⟨w, h, rfl⟩; exact h)⟩, le_rfl⟩
theorem isPrimeSet_primesOf (K : Subgroup (𝔾 p)) (h : (Place.char '' S).Finite) : IsPrimeSet K (primesOf K S) := 
  ⟨fun g hg _ ⟨w, hw, a, ha, e⟩ => ⟨w, hw, g * a, mul_mem hg ha, by rw [mul_smul, e]⟩,
    h.subset (by rintro _ ⟨_, ⟨w, hw, a, -, rfl⟩, rfl⟩; exact ⟨w, hw, by simp⟩)⟩
theorem IsPrimeSet.exists_reps {K : LimitField p} (h : IsPrimeSet K S) : ∃ (n : ℕ) (v : Fin n → Place p), IsReps K S v := by
  have := h.finite.to_subtype
  choose u _ hu using fun c : Place.char '' S => c.2
  have fin : (Place.prime K.toSubgroup '' S).Finite := by
    refine (Set.finite_range fun x : (Place.char '' S) × (𝔾 p ⧸ K.toSubgroup) => (x.2.out⁻¹ • u x.1).prime K).subset ?_
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨g, hg⟩ := Place.char_eq_iff.1 (hu ⟨_, w, hw, rfl⟩).symm
    exact ⟨(⟨_, w, hw, rfl⟩, g), Place.prime_eq_of_mem
      ⟨_, QuotientGroup.eq.1 (QuotientGroup.out_eq' (g : 𝔾 p ⧸ K.toSubgroup)), by rw [mul_smul, hg]⟩⟩
  obtain ⟨n, f, hf, e⟩ := fin.fin_param
  choose v hv ev using fun i => e.le ⟨i, rfl⟩
  refine ⟨n, v, hv, fun w hw => ?_, fun i j g hg h => hf ?_⟩
  · obtain ⟨i, hi⟩ := e.ge ⟨w, hw, rfl⟩
    exact ⟨i, ((ev i).trans hi).ge (w.mem_prime_self _)⟩
  · rw [← ev, ← ev, Place.prime_eq_of_mem ⟨g, hg, h⟩]
theorem IsReps.sum_relIndex {L : LimitField p} (hL : L ≤ K) {ι : Type*} [Fintype ι] {v : ι → Place p}
    (h : IsReps L (w.prime K) v) : ∑ i, L.toSubgroup.relIndex ((v i).D ⊓ K) = L.toSubgroup.relIndex K := by
  choose g hg e using h.mem
  have e' : ∀ i, (g i)⁻¹ • v i = w := fun i => inv_smul_eq_iff.2 (e i).symm
  let F : (Σ i, ↥((v i).D ⊓ K) ⧸ L.toSubgroup.subgroupOf _) → K ⧸ L.toSubgroup.subgroupOf K := fun x =>
    Quotient.map' (fun d : ↥((v x.1).D ⊓ K) => (⟨(g x.1)⁻¹ * d, mul_mem (inv_mem (hg _)) d.2.2⟩ : K))
      (fun a b => by simp [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf, mul_assoc]) x.2
  refine Nat.card_sigma.symm.trans (Nat.card_eq_of_bijective F ⟨?_, ?_⟩)
  · rintro ⟨i, ⟨a⟩⟩ ⟨j, ⟨b⟩⟩ hab
    have h1 : ((g i)⁻¹ * a)⁻¹ * ((g j)⁻¹ * b) ∈ L.toSubgroup := (QuotientGroup.eq (s := L.toSubgroup.subgroupOf K)).1 hab
    obtain rfl : j = i := h.inj j i _ h1 (by
      rw [mul_smul, inv_smul_eq_iff, mul_smul, mul_smul, Place.mem_D.1 a.2.1, Place.mem_D.1 b.2.1, e', e'])
    exact congrArg (Sigma.mk j) ((QuotientGroup.eq (a := a) (b := b)).2 (by simpa [Subgroup.mem_subgroupOf, mul_assoc] using h1))
  · rintro ⟨k⟩
    obtain ⟨i, l, hl, el⟩ := h.surj _ ⟨k.1⁻¹, inv_mem k.2, rfl⟩
    refine ⟨⟨i, QuotientGroup.mk ⟨g i * k * l, Subgroup.mem_inf.2 ⟨?_, mul_mem (mul_mem (hg i) k.2) (hL hl)⟩⟩⟩,
      (QuotientGroup.eq (b := k)).2 ?_⟩
    · rw [Place.mem_D, mul_smul, el, mul_smul, smul_inv_smul, e]
    · simpa [Subgroup.mem_subgroupOf, mul_assoc] using hl
theorem LimitField.exists_level (L : LimitField p) : ∃ S : Set (Place p), IsLevel ⊤ S ∧ ∀ w ∉ S, w.I ≤ L := by
  obtain ⟨M, hM⟩ := GaloisSeq.exists_field_subset L.mem_nhds_one
  obtain ⟨B, hB⟩ := M.bdd_ram
  choose T hT hI using hB
  let c : Fin B → Germ (NatHyperfilter : Filter ℕ) ℕ := fun i => ↑(fun m => (T m).toList.getD i 0)
  refine ⟨_, (isLevel_pPlaces ⊤).union (T := Place.char ⁻¹' Set.range c)
    ⟨fun g _ w hw => by simpa using hw, (Set.finite_range c).subset (Set.image_preimage_subset _ _)⟩, fun w hw x hx => hM ?_⟩
  obtain ⟨g, v, rfl⟩ := w.exists_eq_smul_ofSeq
  have h1 : ∀ᶠ m in NatHyperfilter, ∀ i : Fin B, ¬ (T m).toList.getD i 0 = (v m).char := eventually_all.2 fun i =>
    Ultrafilter.eventually_not.2 fun h => hw (.inr ⟨i, (Germ.coe_eq.2 h).trans (Place.Aux.char_eq g v).symm⟩)
  have h2 : g⁻¹ * x * g ∈ M.field.toSubgroup := by
    refine limSub_subset M.field.isClosed (fun s hs => (M.ofSeq_mem_field s).2 (h1.mono fun m hm =>
      hI m (v m) (fun h => ?_) (hs m))) (Place.Aux.mem_I.1 hx)
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem (Finset.mem_toList.2 h)
    exact hm ⟨i, hi.trans_le (by simpa using hT m)⟩ (by rw [List.getD_eq_getElem _ _ hi, e])
  simpa [mul_assoc] using Subgroup.Normal.conj_mem inferInstance _ h2 g

theorem isClosed_ramKer (K : Subgroup (𝔾 p)) (S : Set (Place p)) : IsClosed (ramKer K S : Set (𝔾 p)) := isClosed_closure
theorem I_le_ramKer (K : Subgroup (𝔾 p)) (h : w ∉ S) : w.I ⊓ K ≤ ramKer K S := 
  fun x hx => subset_closure (Subgroup.subset_closure ⟨w, h, 1, one_mem _, x, hx, by simp⟩)
theorem ramKer_le (K : LimitField p) (S : Set (Place p)) : ramKer K S ≤ K := by
  refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_) K.isClosed
  rintro _ ⟨w, -, g, hg, x, hx, rfl⟩
  exact mul_mem (mul_mem hg hx.2) (inv_mem hg)
theorem conj_mem_ramKer (hg : g ∈ K) (hx : x ∈ ramKer K S) : g * x * g⁻¹ ∈ ramKer K S := ramKer_le_comap_conj K S hg hx
theorem ramKer_le_iff (hS : IsStable K S) (hL : IsClosed (L : Set (𝔾 p))) : ramKer K S ≤ L ↔ UnramOutside K L S := by
  refine ⟨fun h w hw => (I_le_ramKer K hw).trans h, fun h => Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_) hL⟩
  rintro _ ⟨w, hw, g, hg, x, hx, rfl⟩
  exact h (g • w) (mt (hS.smul_mem_iff hg).1 hw) ⟨Place.conj_mem_I_smul.2 hx.1, K.mul_mem (K.mul_mem hg hx.2) (inv_mem hg)⟩
theorem ramKer_mono (hL : L ≤ K) (hS : S ⊆ T) : ramKer L T ≤ ramKer K S := by
  refine Subgroup.topologicalClosure_mono (Subgroup.closure_mono ?_)
  rintro _ ⟨w, hw, g, hg, x, hx, rfl⟩
  exact ⟨w, fun h => hw (hS h), g, hL hg, x, ⟨hx.1, hL hx.2⟩, rfl⟩
theorem ramKer_eq (hS : IsStable K S) (hL : L ≤ K) (h : UnramOutside K L S) : ramKer L S = ramKer K S := 
  (ramKer_mono hL le_rfl).antisymm ((ramKer_le_iff hS (isClosed_ramKer _ _)).2 fun w hw =>
    (le_inf inf_le_left (h w hw)).trans (I_le_ramKer L hw))

theorem toCl_surjective (K : Subgroup (𝔾 p)) (S : Set (Place p)) : Function.Surjective (toCl K S) := Quot.mk_surjective
theorem cl_of_mem (h : g ∈ K) : cl K S g = toCl K S ⟨g, h⟩ := dif_pos h
@[simp] theorem cl_coe (g : K) : cl K S g = toCl K S g := dif_pos g.2
theorem cl_mul (hg : g ∈ K) (hx : x ∈ K) : cl K S (g * x) = cl K S g * cl K S x := by
  rw [cl_of_mem hg, cl_of_mem hx, cl_of_mem (mul_mem hg hx), ← map_mul]; rfl
theorem cl_eq_one_of_mem_ramKer (h : g ∈ ramKer K S) : cl K S g = 1 := by
  classical
  refine dite_eq_right_iff.2 fun hg => (isClosed_singleton.preimage (toCl K S).continuous).closure_subset
    (closure_subtype.2 (closure_mono ?_ h))
  refine (Subgroup.closure_le ((toCl K S).toMonoidHom.ker.map K.subtype)).2 ?_
  rintro _ ⟨w, hw, a, ha, x, hx, rfl⟩
  exact ⟨_, (MonoidHom.normal_ker (toCl K S).toMonoidHom).conj_mem ⟨x, hx.2⟩ (toCl_inertia hw hx.1) ⟨a, ha⟩, rfl⟩
theorem cl_eq_one_of_mem_I (hw : w ∉ S) (h : g ∈ w.I) : cl K S g = 1 := by
  classical exact dite_eq_right_iff.2 fun _ => toCl_inertia hw h
theorem Cl.map_cl (hK : L ≤ K) (hS : S ⊆ T) (hx : x ∈ L) : Cl.map hK hS (cl L T x) = cl K S x := by
  rw [cl_of_mem hx, cl_of_mem (hK hx)]
  exact congrArg (toCl K S) (Subtype.ext (by simp))
theorem Cl.conj_cl (hK : ∀ x ∈ L, g * x * g⁻¹ ∈ K) (hS : ∀ w, g • w ∈ S → w ∈ T) (hx : x ∈ L) :
    Cl.conj g hK hS (cl L T x) = cl K S (g * x * g⁻¹) := by rw [cl_of_mem hx, cl_of_mem (hK x hx)]; rfl
theorem Cl.map_surjective (K : Subgroup (𝔾 p)) (hS : S ⊆ T) : Function.Surjective (Cl.map (le_refl K) hS) := 
  (toCl_surjective K S).forall.2 fun x => ⟨_, (Cl.map_cl _ hS x.2).trans (cl_coe x)⟩
theorem Cl.exists_pow_mem {K : LimitField p} (U : OpenSubgroup (Cl K S)) : ∃ n : ℕ, ∀ a, a ^ p ^ n ∈ U := by
  have : ∀ᶠ n in atTop, ∀ b : Cl K S, b ^ p ^ n ∉ (U : Set (Cl K S))ᶜ := by
    refine U.isOpen.isClosed_compl.isCompact.induction_on (p := fun C => ∀ᶠ n : ℕ in atTop, ∀ b : Cl K S, b ^ p ^ n ∉ C)
      (by simp) (fun _ _ h e => e.mono fun _ e b hb => e b (h hb))
      (fun _ _ e e' => (e.and e').mono fun _ e b hb => hb.elim (e.1 b) (e.2 b)) fun a ha => ?_
    obtain ⟨V, hV, n, hn⟩ := Cl.residually_p _ _ a fun e => ha (e ▸ one_mem U)
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (V.isClosed.compl_mem_nhds hV), (eventually_ge_atTop n).mono fun k hk b hb => hb ?_⟩
    rw [← pow_sub_mul_pow p hk, pow_mul]; exact hn _
  exact this.exists.imp fun n h a => not_not.1 (h a)
theorem Cl.ker_map (K : LimitField p) (hS : S ⊆ T) : (Cl.map (le_refl K.toSubgroup) hS).toMonoidHom.ker =
    (Subgroup.closure {a | ∃ w ∈ T \ S, ∃ x ∈ w.I ⊓ K, a = cl K T x}).topologicalClosure := by
  refine le_antisymm (fun a ha => ?_) (Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_)
    (isClosed_singleton.preimage (Cl.map le_rfl hS).continuous))
  · obtain ⟨x, rfl⟩ := toCl_surjective _ _ a
    have hx : toCl K.toSubgroup S x = 1 := by rw [← cl_coe, ← Cl.map_cl le_rfl hS x.2, cl_coe]; exact ha
    refine (ProfiniteGrp.closedSubgroup_eq_sInf_open ⟨_, Subgroup.isClosed_topologicalClosure _⟩).ge
      (Subgroup.mem_sInf.2 fun N hN => ?_)
    refine clKer_le_comap_open (S := S) (toCl _ T) ⟨N, hN.1⟩ (Cl.exists_pow_mem _) (fun w hw y hy => ?_)
      ((QuotientGroup.eq_one_iff x).1 hx)
    by_cases hT : w ∈ T
    · exact hN.2 (subset_closure (Subgroup.subset_closure ⟨w, ⟨hT, hw⟩, y, ⟨hy, y.2⟩, (cl_coe y).symm⟩))
    · rw [toCl_inertia hT hy]; exact one_mem _
  · rintro _ ⟨w, hw, x, hx, rfl⟩
    exact (Cl.map_cl le_rfl hS (Subgroup.mem_inf.1 hx).2).trans (cl_eq_one_of_mem_I hw.2 hx.1)
theorem Cl.exists_lift {A : Type*} [CommGroup A] [TopologicalSpace A]
    (hA : ∀ a : A, a ≠ 1 → ∃ U : OpenSubgroup A, a ∉ U ∧ ∃ n : ℕ, ∀ b : A, b ^ p ^ n ∈ U)
    (f : K →ₜ* A) (hf : ∀ w ∉ S, ∀ x : K, ↑x ∈ w.I → f x = 1) :
    ∃ F : Cl K S →ₜ* A, ∀ x, F (toCl K S x) = f x := by
  have h : clKer K S ≤ f.toMonoidHom.ker := fun x hx => by
    by_contra h
    obtain ⟨U, h1, h2⟩ := hA (f x) h
    exact h1 (clKer_le_comap_open f U h2 (fun w hw y hy => by rw [hf w hw y hy]; exact one_mem _) hx)
  exact ⟨⟨QuotientGroup.lift _ f.toMonoidHom h, continuous_quot_lift _ f.continuous⟩, fun _ => rfl⟩

namespace ImagQuad
variable (E : ImagQuad p)
theorem P_subset : E.P ⊆ pPlaces p := by rintro _ ⟨g, -, rfl⟩; exact Place.smul_mem_pPlaces.2 E.v_mem
theorem Pbar_subset_pPlaces : E.ConjugatePlaces ⊆ pPlaces p := fun _ h => h.1
theorem P_union_Pbar_eq_pPlaces : E.P ∪ E.ConjugatePlaces = pPlaces p := sup_sdiff_cancel_right E.P_subset
theorem disjoint : Disjoint E.P E.ConjugatePlaces := disjoint_sdiff_self_right
@[simp] theorem star_E : E.star.E = E.E := rfl
theorem smul_v_mem_P : g • E.v ∈ E.P ↔ g ∈ E.E.toSubgroup :=
  ⟨fun ⟨a, ha, e⟩ => Place.Aux.mem ha (E.split (by rw [Place.mem_D, mul_smul, ← e, inv_smul_smul])), fun h => ⟨g, h, rfl⟩⟩
theorem smul_mem_P' (hg : g ∉ E.E.toSubgroup) : g • w ∈ E.P ↔ w ∈ E.ConjugatePlaces := by
  by_cases hw : w ∈ pPlaces p
  · obtain ⟨a, rfl⟩ := Place.char_eq_iff.1 (Eq.trans E.v_mem (Eq.symm hw))
    show _ ↔ _ ∈ pPlaces p ∧ _ ∉ E.P
    rw [smul_smul, smul_v_mem_P, smul_v_mem_P, Subgroup.mul_mem_iff_of_index_two E.index_eq]; tauto
  · exact iff_of_false (fun h => hw (Place.smul_mem_pPlaces.1 (E.P_subset h))) fun h => hw h.1
@[simp] theorem star_P : E.star.P = E.ConjugatePlaces := by
  have hc : complexConjugation p ∉ E.E.toSubgroup := by simpa using E.complex 1
  have hn := Subgroup.normal_of_index_eq_two E.index_eq
  ext w
  rw [← E.smul_mem_P' hc]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨_, hn.conj_mem g hg (complexConjugation p), by rw [inv_eq_of_mul_eq_one_left complexConjugation_sq₂, mul_smul, mul_smul]; rfl⟩
  · rintro ⟨g, hg, e⟩
    refine ⟨_, hn.conj_mem g hg (complexConjugation p), ?_⟩
    show _ • complexConjugation p • E.v = w
    rw [mul_smul, inv_smul_smul, mul_smul, e, smul_smul, complexConjugation_sq₂, one_smul]
@[simp] theorem star_Pbar_eq_P : E.star.ConjugatePlaces = E.P := by rw [ConjugatePlaces, star_P]; exact sdiff_sdiff_eq_self E.P_subset
theorem P_nonempty : E.P.Nonempty := ⟨_, Place.mem_prime_self _ _⟩
theorem nonempty_Pbar : E.ConjugatePlaces.Nonempty := E.star_P ▸ E.star.P_nonempty
theorem isPrimeSet_P (h : K ≤ E.E) : IsPrimeSet K E.P := (Place.isPrimeSet_prime _ _).mono h
theorem isPrimeSet_conjugatePlaces (h : K ≤ E.E) : IsPrimeSet K E.ConjugatePlaces := E.star_P ▸ E.star.isPrimeSet_P h
theorem smul_mem_P (hg : g ∉ E.E) : g • w ∈ E.P ↔ w ∈ E.ConjugatePlaces := E.smul_mem_P' hg
theorem smul_mem_conjugatePlaces_iff (hg : g ∉ E.E) : g • w ∈ E.ConjugatePlaces ↔ w ∈ E.P := by simpa using E.star.smul_mem_P (w := w) hg
theorem sum_locDeg {K : LimitField p} (hK : K ≤ E.E) {ι : Type*} [Fintype ι] {v : ι → Place p}
    (h : IsReps K E.P v) : ∑ i, (v i).locDeg K = K.toSubgroup.relIndex E.E := by
  rw [← IsReps.sum_relIndex (K := E.E.toSubgroup) hK h]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨g, hg, e⟩ := h.mem i
  rw [Place.locDeg, inf_of_le_left]
  intro x hx
  rw [← e, Place.mem_D_smul] at hx
  simpa [mul_assoc] using mul_mem (mul_mem hg (E.split hx)) (inv_mem hg)
end ImagQuad
end ArtinSoluble
