import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cohomology.LowDegrees
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cohomology.Vanishing
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
namespace ArtinSoluble.DiscreteCohomology
variable {p : ℕ} [hp : Fact p.Prime] {K H : Subgroup (𝔾 p)} {L : LimitField p} {R M : Type} [Ring R] [AddCommGroup M]
  [Module R M] {ρ : Representation R K M} {w : Place p} {φ : K}

omit hp in
theorem frob_decomp (e : K ⊓ H = w.D ⊓ L.toSubgroup) (hφ : w.IsFrob L φ) (U : OpenNormalSubgroup (𝔾 p)) (g : K)
    (hg : (g : 𝔾 p) ∈ H) : ∃ (n : ℤ) (ν u : K), (ν : 𝔾 p) ∈ H ⊓ w.I ∧ (u : 𝔾 p) ∈ H ∧ (u : 𝔾 p) ∈ U ∧ g = φ ^ n * ν * u := by
  have φH : (φ : 𝔾 p) ∈ H := (e.ge ⟨hφ.mem_D, hφ.mem⟩).2
  have := hφ.D_le (H := Subgroup.zpowers (φ : 𝔾 p) ⊔ w.I ⊓ L.toSubgroup ⊔ U.toSubgroup)
    (Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono le_sup_right U.isOpen')) (le_sup_right.trans le_sup_left)
    (Subgroup.mem_sup_left (Subgroup.mem_sup_left (Subgroup.mem_zpowers _))) (e.le ⟨g.2, hg⟩)
  obtain ⟨a, ha, u, hu, eg⟩ := Subgroup.mem_sup_of_normal_right.1 this
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right] at ha
  · obtain ⟨_, ⟨n, rfl⟩, ν, hν, rfl⟩ := ha
    have m := e.ge ⟨w.I_le_D hν.1, hν.2⟩
    refine ⟨n, ⟨ν, m.1⟩, (φ ^ n * ⟨ν, m.1⟩)⁻¹ * g, ⟨m.2, hν.1⟩,
      H.mul_mem (H.inv_mem (H.mul_mem (H.zpow_mem φH n) m.2)) hg, ?_, by group⟩
    have : (((φ ^ n * ⟨ν, m.1⟩)⁻¹ * g : K) : 𝔾 p) = u := by simp [← eg, mul_assoc]
    rwa [this]
  · refine Subgroup.zpowers_le.2 (Subgroup.mem_normalizer_iff.2 fun x => ?_)
    rw [Subgroup.mem_inf, Subgroup.mem_inf, mul_mem_cancel_right (inv_mem hφ.mem), mul_mem_cancel_left hφ.mem,
      ← Place.conj_mem_I_smul (g := φ) (x := x), Place.mem_D.1 hφ.mem_D]

omit hp in
theorem unramified_cocycle_eq_zero_of_frobenius (e : K ⊓ H = w.D ⊓ L.toSubgroup) (hφ : w.IsFrob L φ) {h : K → M} (hh : h ∈ Z1 ρ H)
    (hI : ∀ g : K, (g : 𝔾 p) ∈ H ⊓ w.I → h g = 0) (z : h φ = 0) (g : K) (hg : (g : 𝔾 p) ∈ H) : h g = 0 := by
  let V : Subgroup K :=
    { carrier := {g | (g : 𝔾 p) ∈ H ∧ h g = 0}
      one_mem' := ⟨H.one_mem, Z1.map_one hh⟩
      mul_mem' := fun a b => ⟨H.mul_mem a.1 b.1, by simp [hh.2 _ _ a.1 b.1, a.2, b.2]⟩
      inv_mem' := fun {g} a => ⟨H.inv_mem a.1, by simpa [Z1.map_one hh, a.2] using (hh.2 g⁻¹ g (H.inv_mem a.1) a.1).symm⟩ }
  obtain ⟨U, hU⟩ := hh.1
  obtain ⟨n, ν, u, hν, uH, uU, rfl⟩ := frob_decomp e hφ U g hg
  have m : φ ^ n * ν ∈ V := V.mul_mem (V.zpow_mem ⟨(e.ge ⟨hφ.mem_D, hφ.mem⟩).2, z⟩ n) ⟨hν.1, hI ν hν⟩
  exact (hU _ u m.1 uH uU).trans m.2

theorem exists_intCocycle {a : ℕ} (tors : ∀ m : M, p ^ a • m = 0) (ρ : Representation R K M) (φ : K) (m : M) :
    ∃ (c : ℤ → M) (b : ℕ), c 0 = 0 ∧ c 1 = m ∧ (∀ i j, c (i + j) = c i + ρ (φ ^ i) (c j)) ∧
      ∀ n, ρ (φ ^ n) m = m → (p : ℤ) ^ b ∣ n → c n = 0 := by
  obtain ⟨c, c1, ca⟩ : ∃ c : ℤ → M, c 1 = m ∧ ∀ i j, c (i + j) = c i + ρ (φ ^ i) (c j) := by
    let T : Equiv.Perm M := ⟨fun x => m + ρ φ x, fun x => ρ φ⁻¹ (x - m), fun x => by simp, fun x => by simp⟩
    have aff : ∀ (n : ℤ) x, (T ^ n) x = (T ^ n) 0 + ρ (φ ^ n) x := fun n x => by
      induction n using Int.induction_on with
      | zero => simp
      | succ n ih =>
        rw [add_comm (n : ℤ), zpow_one_add, zpow_one_add, Equiv.Perm.mul_apply, ih, Equiv.Perm.mul_apply, map_mul]
        exact (congrArg (m + ·) (map_add (ρ φ) _ _)).trans (add_assoc _ _ _).symm
      | pred n ih =>
        rw [sub_eq_neg_add, zpow_add, zpow_add, zpow_neg_one, zpow_neg_one, Equiv.Perm.mul_apply, ih,
          Equiv.Perm.mul_apply, map_mul]
        exact (congrArg (ρ φ⁻¹) (add_sub_right_comm _ _ m)).trans (map_add _ _ _)
    exact ⟨fun n => (T ^ n) 0, by simp [T], fun i j => by simp only [zpow_add]; exact aff i _⟩
  have c0 : c 0 = 0 := by simpa using ca 0 0
  let := MulAction.compHom M ρ
  have per : ∀ n : ℤ, ρ (φ ^ n) m = m ↔ (MulAction.period φ m : ℤ) ∣ n := fun n =>
    MulAction.zpow_smul_eq_iff_period_dvd (g := φ) (a := m)
  generalize MulAction.period φ m = r at per
  have fix : φ ∈ MulAction.stabilizer K (c r) := by
    have := (ca 1 r).symm.trans (add_comm (1 : ℤ) r ▸ ca r 1)
    rw [c1, (per r).2 dvd_rfl, zpow_one, add_comm] at this
    exact add_right_cancel this
  have step : ∀ j : ℤ, c (r * (j + 1)) = c (r * j) + c r := fun j => by
    rw [mul_add_one, ca]; exact congrArg _ (Subgroup.zpow_mem _ fix _)
  have lin : ∀ j : ℤ, c (r * j) = j • c r := fun j => by
    induction j using Int.induction_on with
    | zero => simp [c0]
    | succ j ih => rw [step, ih, add_smul, one_smul]
    | pred j ih => rw [sub_smul, one_smul, ← ih, eq_sub_iff_add_eq, ← step, sub_add_cancel]
  rcases eq_or_ne r 0 with rfl | r0
  · exact ⟨c, 0, c0, c1, ca, fun n h _ => by rw [show n = 0 by simpa using (per n).1 h, c0]⟩
  obtain ⟨b, r', cop, er⟩ := Nat.exists_eq_pow_mul_and_not_dvd r0 p hp.out.ne_one
  refine ⟨c, b + a, c0, c1, ca, fun n h dv => ?_⟩
  obtain ⟨j, rfl⟩ := (per n).1 h
  have pp := Nat.prime_iff_prime_int.1 hp.out
  rw [er, pow_add, Nat.cast_mul, Nat.cast_pow, mul_assoc, mul_dvd_mul_iff_left (pow_ne_zero _ pp.ne_zero)] at dv
  obtain ⟨j, rfl⟩ := pp.pow_dvd_of_dvd_mul_left a (by exact_mod_cast cop) dv
  rw [lin, mul_smul, ← Nat.cast_pow, natCast_zsmul, tors]

theorem exists_unramified_cocycle_frobenius_eq (e : K ⊓ H = w.D ⊓ L.toSubgroup) (hφ : w.IsFrob L φ) {a : ℕ} (hρ : IsModOf (p ^ a) ρ H w.I)
    (m : M) : ∃ h ∈ Z1 ρ H, (∀ g : K, (g : 𝔾 p) ∈ H ⊓ w.I → h g = 0) ∧ h φ = m := by
  have φH : (φ : 𝔾 p) ∈ H := (e.ge ⟨hφ.mem_D, hφ.mem⟩).2
  obtain ⟨c, b, c0, c1, ca, cz⟩ := exists_intCocycle hρ.tors ρ φ m
  obtain ⟨U₁, h₁⟩ := hρ.smooth m
  have cU : ∀ u : K, (u : 𝔾 p) ∈ U₁ → ∀ n, ρ u (c n) = c n := fun u hu n => by
    have st : ∀ n, ρ u (c (n + 1)) = c (n + 1) ↔ ρ u (c n) = c n := fun n => by
      have : ρ u (ρ (φ ^ n) m) = ρ (φ ^ n) m := by
        simpa using congrArg (ρ (φ ^ n)) (h₁ ((φ ^ n)⁻¹ * u * φ ^ n) (U₁.isNormal'.conj_mem' _ hu _))
      rw [ca, c1, map_add, this, add_left_inj]
    induction n using Int.induction_on with
    | zero => simp [c0]
    | succ n ih => exact (st _).2 ih
    | pred n ih => exact (st _).1 (by rwa [sub_add_cancel])
  obtain ⟨f, fI, fφ⟩ := Place.exists_unramChar L w
  let W := (Ideal.span {(p : ℤ_[p]) ^ b}).toAddSubgroup.toSubgroup.comap f.toMonoidHom
  obtain ⟨U₂, h₂⟩ : ∃ U : OpenNormalSubgroup (𝔾 p), ∀ x : ↥(w.D ⊓ L.toSubgroup), (x : 𝔾 p) ∈ U → x ∈ W := by
    have o : IsOpen (Ideal.span {(p : ℤ_[p]) ^ b} : Set ℤ_[p]) := by
      convert IsUltrametricDist.isOpen_closedBall (0 : ℤ_[p]) (r := (p : ℝ) ^ (-b : ℤ))
        (zpow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))
      ext x; rw [SetLike.mem_coe, ← PadicInt.norm_le_pow_iff_mem_span_pow, mem_closedBall_zero_iff]
    obtain ⟨t, ht, et⟩ := isOpen_induced_iff.1 (o.preimage (continuous_toAdd.comp f.continuous))
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ht ((Set.ext_iff.1 et 1).2 W.one_mem)
    exact ⟨U, fun x hx => (Set.ext_iff.1 et x).1 (hU hx)⟩
  let V : Subgroup K :=
    { carrier := {g | (g : 𝔾 p) ∈ W.map (Subgroup.subtype _) ∧ ∀ n, ρ g (c n) = c n}
      one_mem' := ⟨Subgroup.one_mem _, by simp⟩
      mul_mem' := fun a b => ⟨Subgroup.mul_mem _ a.1 b.1, by simp [a.2, b.2]⟩
      inv_mem' := fun {g} a => ⟨Subgroup.inv_mem _ a.1, fun n => by simpa using (congrArg (ρ g⁻¹) (a.2 n)).symm⟩ }
  have VI : ∀ ν : K, (ν : 𝔾 p) ∈ H ⊓ w.I → ν ∈ V := fun ν h =>
    ⟨⟨⟨ν, e.le ⟨ν.2, h.1⟩⟩, Subgroup.ker_le_comap _ _ (fI _ h.2), rfl⟩, fun _ => hρ.triv ν h _⟩
  have VU : ∀ u : K, (u : 𝔾 p) ∈ H → (u : 𝔾 p) ∈ U₁ ⊓ U₂ → u ∈ V := fun u h h' =>
    ⟨⟨⟨u, e.le ⟨u.2, h⟩⟩, h₂ _ h'.2, rfl⟩, cU u h'.1⟩
  have Vφ : ∀ n : ℤ, φ ^ n ∈ V → c n = 0 := by
    rintro n ⟨⟨x, hx, ex⟩, h⟩
    obtain rfl : x = ⟨φ, e.le ⟨φ.2, φH⟩⟩ ^ n := Subtype.ext ex
    have : (f (⟨φ, e.le ⟨φ.2, φH⟩⟩ ^ n)).toAdd ∈ Ideal.span {(p : ℤ_[p]) ^ b} := hx
    rw [map_zpow, fφ _ hφ, Ideal.mem_span_singleton] at this
    exact cz n (c1 ▸ h 1) (by simpa using this)
  obtain ⟨h, hh⟩ : ∃ h : K → M, ∀ n : ℤ, ∀ v ∈ V, h (φ ^ n * v) = c n := by
    have : Function.FactorsThrough c fun n => ((φ ^ n : K) : K ⧸ V) := fun i j h => by
      simpa [Vφ (-i + j) (by rw [zpow_add, zpow_neg]; exact QuotientGroup.eq.1 h)] using (ca i (-i + j)).symm
    obtain ⟨F, hF⟩ := (Function.factorsThrough_iff _).1 this
    exact ⟨fun g => F g, fun n v hv => by simp only [QuotientGroup.mk_mul_of_mem _ hv]; exact (congrFun hF n).symm⟩
  have dec : ∀ g : K, (g : 𝔾 p) ∈ H → ∃ n : ℤ, ∃ v ∈ V, (v : 𝔾 p) ∈ H ∧ g = φ ^ n * v := fun g hg => by
    obtain ⟨n, ν, u, hν, uH, uU, rfl⟩ := frob_decomp e hφ (U₁ ⊓ U₂) g hg
    exact ⟨n, ν * u, V.mul_mem (VI ν hν) (VU u uH uU), H.mul_mem hν.1 uH, mul_assoc _ _ _⟩
  refine ⟨h, ⟨⟨U₁ ⊓ U₂, fun g u hg uH uU => ?_⟩, fun g g' hg hg' => ?_⟩,
    fun g hg => by simpa [c0] using hh 0 g (VI g hg), by simpa [c1] using hh 1 1 V.one_mem⟩
  · obtain ⟨n, v, hv, -, rfl⟩ := dec g hg
    rw [mul_assoc, hh n _ (V.mul_mem hv (VU u uH uU)), hh n v hv]
  · obtain ⟨n, v, hv, vH, rfl⟩ := dec g hg
    obtain ⟨n', v', hv', -, rfl⟩ := dec g' hg'
    have xH : (((φ ^ n')⁻¹ : K) : 𝔾 p) ∈ H := H.inv_mem (H.zpow_mem φH n')
    have := VI ((φ ^ n')⁻¹ * v * (φ ^ n')⁻¹⁻¹ * v⁻¹) ⟨H.mul_mem (H.mul_mem (H.mul_mem xH vH) (H.inv_mem xH)) (H.inv_mem vH),
      Place.commutator_mem_I (e.le ⟨((φ ^ n')⁻¹).2, xH⟩).1 (e.le ⟨v.2, vH⟩).1⟩
    rw [hh n v hv, hh n' v' hv', map_mul, Module.End.mul_apply, hv.2, ← ca, ← hh _ _ (V.mul_mem (V.mul_mem this hv) hv')]
    congr 1; group

theorem unram_vanish (e : K ⊓ H = w.D ⊓ L.toSubgroup) {a : ℕ} (hρ : IsModOf (p ^ a) ρ H w.I) {n : ℕ} (hn : 2 ≤ n)
    (c : (cx ρ H w.I).H n) : c = 0 := by
  obtain ⟨φ, hφ⟩ := Place.exists_isFrob L w
  have φH := e.ge ⟨hφ.mem_D, hφ.mem⟩
  have e' : K ⊓ H ⊓ H = w.D ⊓ L.toSubgroup := by rw [inf_right_idem, e]
  have van := cohomology_eq_zero_of_rightExact (K := K ⊓ H) (H := H) (N := w.I) (n := 1) (e := p ^ a) (ρ := ρ.comp (Subgroup.inclusion inf_le_left))
    (fun g hg ν hν => by
      have m := (K ⊓ H).mul_mem ((K ⊓ H).mul_mem (inv_mem hg) hν.1.1) hg
      exact ⟨⟨m, m.2⟩, by simpa using Place.conj_mem_I (inv_mem (e.le hg)).1 hν.2⟩)
    (fun A B _ _ _ _ α β q eq hα hβ surj c => by
      obtain ⟨f, d, rfl⟩ := Cx.cls_surj _ c
      obtain ⟨m, hm⟩ := surj (inhomogeneousOneCochain _ f.1 ⟨φ, φH⟩)
      obtain ⟨h, hh, hI, hm'⟩ := exists_unramified_cocycle_frobenius_eq (φ := ⟨φ, φH⟩) e' hφ hα m
      obtain ⟨b, db, hb⟩ := exists_homogeneous_cocycle_of_mem_Z1 hh hα.triv hI
      have dz : (cx β H w.I).d 1 ((cxMap eq w.I).f 1 b - f) = 0 := by rw [map_sub, Cx.Hom.closed _ db, d, sub_self]
      have co : IsCochain β H w.I _ := ((cxMap eq w.I).f 1 b - f).2
      refine ⟨Cx.cls _ b db, ?_⟩
      rw [Cx.Hom.H_cls, Cx.cls_eq_cls, mem_B_one_iff dz]
      refine ⟨0, fun g hg => ?_⟩
      rw [map_zero, sub_zero]
      refine unramified_cocycle_eq_zero_of_frobenius (φ := ⟨φ, φH⟩) e' hφ (co.inhomogeneousOneCochain_mem congr(($dz).1)) (co.inhomogeneousOneCochain_eq_zero congr(($dz).1)) ?_ g hg
      exact sub_eq_zero.2 ((congrArg q ((hb ⟨φ, φH⟩ φH.2).trans hm')).trans hm))
    ⟨fun m => (hρ.smooth m).imp fun _ h g hg => h _ hg, hρ.tors, fun g hg => hρ.triv _ hg⟩ hn
  obtain ⟨f, d, rfl⟩ := Cx.cls_surj _ c
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have d' : dF f.1 = 0 := congr(($d).1)
  obtain ⟨b, hb⟩ := (Cx.cls_eq_zero _).1 (van (Cx.cls _ ⟨f.1, (isCochain_comp inf_le_left le_rfl).2 f.2⟩ (Subtype.ext d')))
  have hb' : dF b.1 = f.1 := congr(($hb).1)
  exact (Cx.cls_eq_zero _).2 ⟨⟨b.1, (isCochain_comp inf_le_left le_rfl).1 b.2⟩, Subtype.ext hb'⟩

theorem unram_mem_B2 {ρ : Representation R L.toSubgroup M} {c : L.toSubgroup → L.toSubgroup → M} (hρ : Smooth ρ)
    (hM : ∃ n : ℕ, ∀ m : M, p ^ n • m = 0) (hI : TrivialOn ρ w.I) (hc : c ∈ Z2 ρ w.D)
    (hu : ∀ a b j : L.toSubgroup, (a : 𝔾 p) ∈ w.D → (b : 𝔾 p) ∈ w.D → (j : 𝔾 p) ∈ w.I →
      c (a * j) b = c a b ∧ c a (b * j) = c a b) : c ∈ B2 ρ w.D := by
  obtain ⟨a, ha⟩ := hM
  obtain ⟨f, d, hf, th⟩ := exists_of_Z2 hc hρ
  have t : TrivialOn ρ (w.D ⊓ w.I) := fun g hg => hI g hg.2
  have th := th w.I t (fun g hg ν hν => by simpa using Place.conj_mem_I (inv_mem hg).2 hν) fun a b ν ha hb h => hu a b ν ha hb h.2
  have d' : dF f.1 = 0 := congr(($d).1)
  have := (Cx.cls_eq_zero _).1 (unram_vanish (inf_comm _ _) ⟨hρ, ha, t⟩ le_rfl
    ((cx ρ w.D w.I).cls ⟨f.1, IsCochain.of_through f.2 th⟩ (Subtype.ext d')))
  have := (cochainsRes ρ le_rfl bot_le).mem_B this
  obtain ⟨u, su, eu⟩ := (mem_B_two_iff hρ d).1 this
  exact ⟨u, su, fun a b ha hb => (hf a b ha hb).symm.trans (eu a b ha hb)⟩

end ArtinSoluble.DiscreteCohomology
