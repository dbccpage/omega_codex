import Gln.ArtinConjecture.AllFields.RigidSpaces.OperatorQuotient.Cohomology
import Gln.ArtinConjecture.AllFields.RigidSpaces.ChangeOfCoefficients
namespace ArtinAllFields.OperatorCalculus
open CategoryTheory IsLocalRing Filter

variable {A A' R S : Type} [CommRing A] [CommRing A'] [CommRing R] [CommRing S] {x : A →+* R} {Y Y₁ : Cx A} {z w f f' : End Y}
  {j : ℤ} {r r' : R}

theorem mem_ideal : r ∈ ideal x z j ↔ Val x z j 0 r := by
  refine ⟨fun h => ?_, fun h => Ideal.subset_span h⟩
  simp only [ideal, RankOneValues.val_iff, map_zero] at h ⊢
  induction h using Submodule.span_induction with
  | mem _ h => exact h
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ a b => simpa using a.add b
  | smul c _ _ a => simpa using a.smul c

theorem val_one : Val x z j 1 1 := by rw [RankOneValues.val_iff, map_one]; exact .one

theorem Val.add (h : Val x z j f r) (h' : Val x z j f' r') : Val x z j (f + f') (r + r') := by
  rw [RankOneValues.val_iff] at *; rw [map_add]; exact h.add h'

theorem Val.smul (h : Val x z j f r) (a : A) : Val x z j (a • f) (x a * r) := by
  rw [RankOneValues.val_iff] at *; rw [RankOneValues.rho_smul]; exact h.smul _

theorem Val.iff (h : Val x z j f r) : Val x z j f r' ↔ r - r' ∈ ideal x z j := by
  simp only [mem_ideal, RankOneValues.val_iff, map_zero] at *
  exact ⟨h.sub, fun k => by simpa using h.add (k.smul (-1))⟩

theorem Val.congr (h : Val x z j f r) (e : Null x (z - w : End Y)) (e' : Null x (f - f' : End Y)) : Val x w j f' r := by
  rwa [RankOneValues.val_iff, RankOneValues.rho_congr _ (e j), RankOneValues.rho_congr _ (e' j), ← RankOneValues.val_iff] at h

theorem val_pow_smul {n : ℕ} (hn : n ≠ 0) {c : A} (u : IsUnit (x c)) : Val x (c • z ^ n) j f r ↔ Val x z j f r := by
  rw [RankOneValues.val_iff, RankOneValues.val_iff, RankOneValues.rho_smul, map_pow, RankOneValues.V.smul_iff u, RankOneValues.V.pow_iff hn]

theorem Val.mul (h : Val x z j f r) (h' : Val x z j f' r')
    (c : Null x (f * z - z * f : End Y) ∨ Null x (f' * z - z * f' : End Y)) : Val x z j (f * f') (r * r') := by
  rw [RankOneValues.val_iff] at *; rw [map_mul]; exact h.mul h' (c.imp (RankOneValues.rho_commute _) (RankOneValues.rho_commute _))

theorem Val.mul_through {n : ℕ} {c : R} (s : SplitAt x z j n) (h : Val x z j f r) (hc : Val x z j z c) (h' : Val x z j f' r') :
    Val x z j (f * z ^ n * f') (r * c ^ n * r') := by
  rw [RankOneValues.val_iff] at *; rw [map_mul, map_mul, map_pow]; exact .through (RankOneValues.rho_split_of_splitAt _ s) h hc h'

namespace Cuts

theorem of_ker {y : A →+* S} (h : Cuts x z j) (hk : ∀ a, x a = 0 → IsNilpotent (y a)) (hu : ∀ a, IsUnit (x a) → IsUnit (y a)) :
    Cuts y z j :=
  RankOneValues.cuts_of_jac (fun c u a e => map_add y c a ▸ (hk a e).isUnit_add_left_of_commute u (.all _ _)) hu h (h.riesz.of_ker hk hu)

theorem map (h : Cuts x z j) (g : R →+* S) : Cuts (g.comp x) z j := h.of_ker (fun a e => by simp [e]) fun _ u => u.map g

theorem of_residue [IsLocalRing R] (h : Cuts ((residue R).comp x) z j) (k : Riesz x z) : Cuts x z j :=
  RankOneValues.cuts_of_jac (x := (residue R).comp x) (y := x)
    (fun c u a (e : residue R (x a) = 0) => .of_map (residue R) _ (by rw [map_add, map_add, e, add_zero]; exact u.map _))
    (fun a => IsUnit.of_map (residue R) (x a)) h k

theorem congr (h : Cuts x z j) (e : Null x (z - w : End Y)) : Cuts x w j :=
  have p {i r} (n : ℕ) (k : RankAt x (z ^ n : End Y) i r) : RankAt x (w ^ n : End Y) i r :=
    RankOneValues.rank_congr k (RankOneValues.null_pow (z := z) (w := w) (a := 𝟙 Y) (e i) n)
  ⟨h.riesz.congr e, fun i hi => (h.above i hi).imp p, h.one.imp p⟩

theorem pow_smul (h : Cuts x z j) {n : ℕ} (hn : n ≠ 0) {c : A} (u : IsUnit (x c)) : Cuts x (c • z ^ n) j :=
  have p {i r} (m : ℕ) (k : RankAt x (z ^ m : End Y) i r) : RankAt x ((c • z ^ n) ^ m : End Y) i r := by
    rw [_root_.smul_pow, ← pow_mul]
    exact (RankOneValues.rank_dvd k (pow_dvd_pow z (Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero hn)))).smul _
  ⟨((riesz_pow hn).2 h.riesz).smul u, fun i hi => (h.above i hi).imp p, h.one.imp p⟩

theorem exists_coeff (h : Cuts x z j) : ∃ (c : A) (u : R) (y : Y.X j) (φ : Y.X j →ₗ[A] A), u * x c = 1 ∧
    ∀ f : End Y, Val x z j f (u * x (φ ((f.f j).hom y))) := by
  obtain ⟨c, t, φ, I, u, -, k⟩ := RankOneValues.exists_universal h
  obtain ⟨u, e⟩ := u.exists_left_inv
  refine ⟨c, u, t, φ, e, fun f => ?_⟩
  rw [RankOneValues.val_iff, k (tens x) (.id R) rfl, ← mul_assoc, mul_comm _ u, e]; simp

theorem exists_ideal_map (h : Cuts x z j) :
    ∃ I : Ideal A, I.FG ∧ ∀ (S : Type) [CommRing S] (g : R →+* S), ideal (g.comp x) z j = I.map (g.comp x) := by
  obtain ⟨c, t, φ, I, u, fg, k⟩ := RankOneValues.exists_universal h
  refine ⟨I, fg, fun S _ g => Ideal.ext fun r => ?_⟩
  rw [mem_ideal, RankOneValues.val_iff, k _ g rfl, show ((0 : End Y).f j).hom t = 0 from rfl, map_zero, map_zero, sub_zero]
  exact Ideal.unit_mul_mem_iff_mem _ (u.map g)

theorem exists_val (h : Cuts x z j) (f : End Y) : ∃ r, Val x z j f r :=
  let ⟨_, _, _, _, _, k⟩ := h.exists_coeff; ⟨_, k f⟩

theorem exists_ideal (h : Cuts x z j) : ∃ I : Ideal A, I.FG ∧ ideal x z j = I.map x := h.exists_ideal_map.imp fun _ k => ⟨k.1, k.2 R (.id R)⟩

theorem isUnit (h : Cuts x z j) (v : Val x z j z r) : IsUnit (Ideal.Quotient.mk (ideal x z j) r) := by
  obtain ⟨n, -, Q, u, k⟩ := h.riesz j
  obtain ⟨s, hs⟩ := h.exists_val (Polynomial.aeval z Q.divX)
  have a := (v.mul hs (.inl (Htpy.null x ⟨.refl _⟩))).add (val_one.smul (Q.coeff 0))
  have e := congr(Polynomial.aeval z $(Q.X_mul_divX_add))
  rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] at e
  have b := a.iff.1 (RankOneValues.val_iff.2 (show RankOneValues.V _ _ (0 : R) from ⟨n, by
    have : RankOneValues.rho (tens x) j (z ^ n * Polynomial.aeval z Q) = 0 := RankOneValues.cohomologyMap_eq_zero_of_rankAt _ k
    rw [e, zero_smul, ← map_pow, ← map_mul, this, zero_mul]⟩))
  rw [sub_zero, mul_one, ← Ideal.Quotient.eq_zero_iff_mem, map_add, map_mul, add_eq_zero_iff_eq_neg] at b
  exact isUnit_of_dvd_unit ⟨_, b.symm⟩ (u.map _).neg

theorem ideal_map (h : Cuts x z j) (g : R →+* S) : ideal (g.comp x) z j = (ideal x z j).map g := by
  obtain ⟨I, -, k⟩ := h.exists_ideal_map
  rw [k, show ideal x z j = I.map x from k R (.id R), Ideal.map_map]

theorem val_map (h : Cuts x z j) (g : R →+* S) (v : Val x z j f r) : Val (g.comp x) z j f (g r) := by
  obtain ⟨c, t, φ, I, -, -, k⟩ := RankOneValues.exists_universal h
  rw [RankOneValues.val_iff, k (tens x) (.id R) rfl] at v
  rw [RankOneValues.val_iff, k _ g rfl, ← Ideal.map_map]
  simpa using Ideal.mem_map_of_mem g v

theorem val_lift {φ : A →+* A'} {x : A' →+* R} {Y' : Cx A'} (L : Lift φ Y Y') (h : Cuts (x.comp φ) z j) :
    Val x (L.map z) j (L.map f) r ↔ Val (x.comp φ) z j f r := by
  obtain ⟨c, t, ψ, I, -, -, k⟩ := RankOneValues.exists_universal h
  rw [RankOneValues.val_iff, RankOneValues.val_iff, k (tens (x.comp φ)) (.id R) rfl, ← k (L.C.comp (tens x)) (.id R) rfl]
  generalize tens x = C
  have e (v) : RankOneValues.hmap C j L.e.inv (RankOneValues.hmap C j L.e.hom v) = v := by
    rw [← LinearMap.comp_apply, ← RankOneValues.cohomologyMap_comp₆, L.e.hom_inv_id, RankOneValues.cohomologyMap_id₃]; rfl
  have m (f : End Y) : L.map f = RankOneValues.thru L.e.inv (End.of (L.C.cx.map f)) L.e.hom := rfl
  have c (g : Module.End R (RankOneValues.H C j (L.C.cx.obj Y))) :
      RankOneValues.hmap C j L.e.inv ∘ₗ (RankOneValues.hmap C j L.e.hom ∘ₗ g ∘ₗ RankOneValues.hmap C j L.e.inv) ∘ₗ RankOneValues.hmap C j L.e.hom = g := by ext; simp [e]
  rw [m, m, RankOneValues.rho_thru, RankOneValues.rho_thru, RankOneValues.V.conj_iff e, c]; rfl

theorem ideal_lift {φ : A →+* A'} {x : A' →+* R} {Y' : Cx A'} (L : Lift φ Y Y') (h : Cuts (x.comp φ) z j) :
    ideal x (L.map z) j = ideal (x.comp φ) z j := by
  ext r; rw [mem_ideal, mem_ideal, ← h.val_lift L, map_zero]

variable {z₁ f₁ : End Y₁} {a : Y ⟶ Y₁} {b : Y₁ ⟶ Y} {n : ℕ} {c : R}

theorem compare (h : Cuts x z j) (s : SplitAt x z₁ j n) (hc : Val x z j (a ≫ (z₁ ^ n : End Y₁) ≫ b) c)
    (e : Null x (f ≫ a - a ≫ f₁) ∨ Null x (f₁ ≫ b - b ≫ f)) (e₀ : Null x (f * z - z * f : End Y))
    (e₁ : Null x (f₁ * z₁ - z₁ * f₁ : End Y₁))
    (v : Val x z j f r) (v₁ : Val x z₁ j f₁ r') : c * (r - r') ∈ ideal x z j := by
  change Val x z j (RankOneValues.thru a (z₁ ^ n) b) c at hc
  rw [mem_ideal, RankOneValues.val_iff, map_zero, mul_sub, mul_comm c r']
  rw [RankOneValues.val_iff] at hc v v₁
  rw [RankOneValues.rho_thru, map_pow] at hc
  have k := v₁.eigen (RankOneValues.rho_split_of_splitAt _ s) (RankOneValues.rho_commute _ e₁)
  refine .sub ?_ (hc.smul r')
  rcases e with e | e
  · rw [((RankOneValues.rho_commute _ e₁).pow_right n).eq] at k
    simp only [LinearMap.ext_iff, Module.End.mul_apply] at k
    convert hc.mul v (.inr (RankOneValues.rho_commute _ e₀)) using 1
    ext; simp [RankOneValues.rho_square _ e, k]
  · simp only [LinearMap.ext_iff, Module.End.mul_apply] at k
    rw [mul_comm]
    convert v.mul hc (.inl (RankOneValues.rho_commute _ e₀)) using 1
    ext; simp [← RankOneValues.rho_square _ e, k]

theorem mul_mem_ideal (h : Cuts x z j) (s : SplitAt x z₁ j n) (hc : Val x z j (a ≫ (z₁ ^ n : End Y₁) ≫ b) c) (hr : r ∈ ideal x z₁ j) :
    c * r ∈ ideal x z j := by
  have k {Y Y' : Cx A} {f g : Y ⟶ Y'} (e : f = g) : Null x (f - g) := Htpy.null x ⟨.ofEq e⟩
  simpa using h.compare (f := 0) (f₁ := 0) s hc (.inl (k (Limits.zero_comp.trans Limits.comp_zero.symm))) (k (Commute.zero_left z).eq)
    (k (Commute.zero_left z₁).eq) (mem_ideal.1 (zero_mem _)) (mem_ideal.1 hr)

theorem ideal_eq [IsLocalRing R] (h : Cuts x z j) (h₁ : Cuts x z₁ j) (s : SplitAt x z₁ j n)
    (hc : Val x z j (a ≫ (z₁ ^ n : End Y₁) ≫ b) c) (u : IsUnit c) (ne : ideal x z j ≠ ⊤) : ideal x z₁ j = ideal x z j := by
  obtain ⟨m, t⟩ := h.riesz j
  obtain ⟨c₁, hc₁⟩ := h₁.exists_val (RankOneValues.thru b (z ^ m) a)
  suffices u₁ : IsUnit c₁ from le_antisymm (fun r hr => (Ideal.unit_mul_mem_iff_mem _ u).1 (h.mul_mem_ideal s hc hr))
    fun r hr => (Ideal.unit_mul_mem_iff_mem _ u₁).1 (h₁.mul_mem_ideal t hc₁ hr)
  change Val x z j (RankOneValues.thru a (z₁ ^ n) b) c at hc
  obtain ⟨l, hl⟩ := h.exists_val z
  obtain ⟨d, hd⟩ := h.exists_val (RankOneValues.thru a (z₁ ^ n * z₁ ^ n) b)
  have e : c * l ^ m * c - c₁ * d ∈ ideal x z j := by
    rw [← (hc.mul_through t hl hc).iff, RankOneValues.val_iff]
    have k := (RankOneValues.val_iff.1 hc₁).pow_mul_mul_pow_eq_smul (RankOneValues.rho_split_of_splitAt _ s)
    convert (RankOneValues.val_iff.1 hd).smul c₁ using 1
    simp only [map_mul, map_pow, RankOneValues.rho_thru, LinearMap.ext_iff, Module.End.mul_apply, LinearMap.comp_apply, LinearMap.smul_apply] at k ⊢
    intro v; rw [k, map_smul]
  have := isLocalHom_of_le_jacobson_bot _ ((le_maximalIdeal ne).trans (maximalIdeal_le_jacobson _))
  simp only [← Ideal.Quotient.eq, map_mul, map_pow] at e
  exact .of_map (Ideal.Quotient.mk (ideal x z j)) _ (isUnit_of_dvd_unit ⟨_, e⟩ (((u.map _).mul ((h.isUnit hl).pow m)).mul (u.map _)))

theorem transport (h : Cuts x z₁ j) (ba : Null x (b ≫ a - 𝟙 _)) (ab : Nil x (z * (1 - End.of (a ≫ b))))
    (ca : Null x (z ≫ a - a ≫ z₁)) (cb : Null x (z₁ ≫ b - b ≫ z)) :
    Cuts x z j ∧ ideal x z j = ideal x z₁ j ∧ ∀ f r, Val x z j f r ↔ Val x z₁ j (b ≫ f ≫ a) r := by
  have k := RankOneValues.null_thru ba ab ca cb
  have v (f : End Y) (r) : Val x z j f r ↔ Val x z₁ j (RankOneValues.thru b f a) r := by
    obtain ⟨n, k⟩ := k j
    have e := RankOneValues.cohomologyMap_congr_of_rankAt (tens x) (ba j)
    rw [RankOneValues.cohomologyMap_comp₆, RankOneValues.cohomologyMap_id₃] at e
    rw [RankOneValues.val_iff, RankOneValues.val_iff, ← RankOneValues.V.pow_iff n.succ_ne_zero, ← map_pow, ← RankOneValues.rho_congr _ (k _ n.lt_succ_self), RankOneValues.rho_thru, RankOneValues.rho_thru,
      RankOneValues.V.conj_iff (LinearMap.congr_fun e), map_pow, RankOneValues.V.pow_iff n.succ_ne_zero]
  refine ⟨RankOneValues.cuts_of_thru h k, Ideal.ext fun r => ?_, v⟩
  rw [mem_ideal, mem_ideal, v, show RankOneValues.thru b 0 a = 0 from (by simp : b ≫ 0 ≫ a = 0)]

end Cuts

variable {J I I' : Ideal R} {v v' : End Y → R}

theorem exists_defines [IsNoetherianRing R] [IsAdicComplete J R] (h : Cuts ((Ideal.Quotient.mk J).comp x) z j) :
    ∃ I v, Defines x J z j I v := by
  let q (n : ℕ) := Ideal.Quotient.mk (J ^ n)
  have c (n) : Cuts ((q n).comp x) z j := by
    have nil (r) (h : r ∈ J) : IsNilpotent (q n r) := ⟨n, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow h n)⟩
    have := isLocalHom_of_le_jacobson_bot J (IsAdicComplete.le_jacobson_bot J)
    exact h.of_ker (fun a e => nil _ (Ideal.Quotient.eq_zero_iff_mem.1 e)) fun a u => (IsUnit.of_map (Ideal.Quotient.mk J) (x a) u).map (q n)
  let P (n : ℕ) (f : End Y) (r : R) := Val ((q n).comp x) z j f (q n r)
  have down {n m f r} (le : n ≤ m) (k : P m f r) : P n f r := by
    have := (c m).val_map (Ideal.Quotient.factorPow J le) k
    rwa [← RingHom.comp_assoc, Ideal.Quotient.factor_comp_mk, Ideal.Quotient.factor_mk] at this
  have ex (n f) : ∃ r, P n f r := by
    obtain ⟨r, hr⟩ := (c n).exists_val f
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact ⟨r, hr⟩
  have step (n f r) (k : P n f r) : ∃ s, P (n + 1) f s ∧ q n r = q n s := by
    obtain ⟨s, hs⟩ := ex (n + 1) f
    have e := (c (n + 1)).ideal_map (Ideal.Quotient.factorPow J n.le_succ)
    rw [← RingHom.comp_assoc, Ideal.Quotient.factor_comp_mk] at e
    have := e.le ((Val.iff (down n.le_succ hs)).1 k)
    obtain ⟨t, ht, e⟩ := (Ideal.mem_map_iff_of_surjective _ (Ideal.Quotient.factor_surjective _)).1 this
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
    change q n t = _ at e
    exact ⟨s - t, (Val.iff hs).2 (by rwa [map_sub, sub_sub_cancel]), by rw [map_sub, e, sub_sub_cancel]⟩
  have lim (n f r) (k : P n f r) : ∃ s, (∀ m, P m f s) ∧ q n r = q n s := by
    choose! g g1 g2 using step
    let s (m : ℕ) : R := m.rec r fun m r => g (n + m) f r
    have hs (m) : P (n + m) f (s m) := by
      induction m with
      | zero => exact k
      | succ m ih => exact g1 _ _ _ ih
    have low {a b r s} (le : a ≤ b) (e : q b r = q b s) : q a r = q a s := congrArg (Ideal.Quotient.factorPow J le) e
    have co {m l} (le : m ≤ l) : q (n + m) (s m) = q (n + m) (s l) := by
      induction l, le using Nat.le_induction with
      | base => rfl
      | succ l le ih => exact ih.trans (low (by omega) (g2 _ _ _ (hs l)))
    have sm {m r s} : r ≡ s [SMOD (J ^ m • ⊤ : Ideal R)] ↔ q m r = q m s := by rw [smul_eq_mul, Ideal.mul_top]; rfl
    obtain ⟨t, ht⟩ := IsPrecomplete.prec' (I := J) s fun le => sm.2 (low (Nat.le_add_left _ _) (co le))
    exact ⟨t, fun m => (congrArg (Val _ z j f) (sm.1 (ht m))).mp (down (Nat.le_add_left m n) (hs m)), (co n.zero_le).trans (sm.1 (ht n))⟩
  choose v hv _ using fun f => lim 0 f _ (ex 0 f).choose_spec
  let I := ⨅ n, (ideal ((q n).comp x) z j).comap (q n)
  have hI (n) : ideal ((q n).comp x) z j = I.map (q n) := by
    refine le_antisymm (fun r hr => ?_) (Ideal.map_le_iff_le_comap.2 (iInf_le _ n))
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨s, hs, e⟩ := lim n 0 r (mem_ideal.1 hr)
    exact Set.mem_of_eq_of_mem e (Ideal.mem_map_of_mem _ (Ideal.mem_iInf.2 fun m => mem_ideal.2 (hs m)))
  refine ⟨I, v, fun S _ g ⟨n, e⟩ => ?_⟩
  rw [← Ideal.map_pow] at e
  obtain ⟨g, rfl⟩ : ∃ g' : R ⧸ J ^ n →+* S, g'.comp (q n) = g := ⟨Ideal.Quotient.lift _ g ((Ideal.map_eq_bot_iff_le_ker g).1 e), rfl⟩
  rw [RingHom.comp_assoc]
  exact ⟨(c n).map g, ((c n).ideal_map g).trans (by rw [hI, Ideal.map_map]), fun f => (c n).val_map g (hv f n)⟩

theorem Cuts.defines (h : Cuts x z j) (hv : ∀ f, Val x z j f (v f)) (J : Ideal R) : Defines x J z j (ideal x z j) v :=
  fun _ _ g _ => ⟨h.map g, h.ideal_map g, fun f => h.val_map g (hv f)⟩

theorem Defines.map (h : Defines x J z j I v) (g : R →+* S) {K : Ideal S} {n : ℕ} (hK : J.map g ^ n ≤ K) :
    Defines (g.comp x) K z j (I.map g) (g ∘ v) := by
  rintro T _ k ⟨m, e⟩
  rw [Ideal.map_map]
  refine h T (k.comp g) ⟨n * m, le_bot_iff.1 (le_trans ?_ e.le)⟩
  rw [pow_mul, ← Ideal.map_map, ← Ideal.map_pow]
  exact Ideal.pow_right_mono (Ideal.map_mono hK) m

theorem Defines.unique [IsNoetherianRing R] (hJ : J ≤ Ideal.jacobson ⊥) (h : Defines x J z j I v) (h' : Defines x J z j I' v') :
    I = I' ∧ ∀ f, v f - v' f ∈ I := by
  have nil (n : ℕ) : IsNilpotent (J.map (Ideal.Quotient.mk (J ^ n))) := ⟨n, by rw [← Ideal.map_pow, Ideal.map_quotient_self]; rfl⟩
  have cl (I : Ideal R) (r) (k : ∀ n : ℕ, Ideal.Quotient.mk (J ^ n) r ∈ I.map (Ideal.Quotient.mk (J ^ n))) : r ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Submodule.mem_bot R, ← J.iInf_pow_smul_eq_bot_of_le_jacobson hJ, Submodule.mem_iInf]
    intro n
    rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.Quotient.algebraMap_eq, Ideal.mem_quotient_iff_mem_sup, sup_comm]
    exact Ideal.mem_quotient_iff_mem_sup.1 (k n)
  have a n := (h _ _ (nil n)).2
  have b n := (h' _ _ (nil n)).2
  refine ⟨le_antisymm (fun r hr => cl _ _ fun n => ?_) (fun r hr => cl _ _ fun n => ?_), fun f => cl _ _ fun n => ?_⟩
  · rw [← (b n).1, (a n).1]; exact Ideal.mem_map_of_mem _ hr
  · rw [← (a n).1, (b n).1]; exact Ideal.mem_map_of_mem _ hr
  · rw [← (a n).1, map_sub]; exact ((a n).2 f).iff.1 ((b n).2 f)

end ArtinAllFields.OperatorCalculus
