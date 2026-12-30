import Gln.ArtinConjecture.AllFields.EveryField.Analysis.OrdinaryResolution.RowAction
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.OrdinaryResolution.NormalisedOperators
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.Existence
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.EF.An.OrdinaryResolution
open ArtinSoluble.L ArtinSoluble.L.Loc CategoryTheory _root_.ArtinAllFields.Cx _root_.ArtinAllFields.Cx.Lc Sh Filter Topology
open Function (curry uncurry)
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K R : Type} [Field K] [NumberField K] [CommRing R] (V : Places p K) (𝒱 : Weight N) (X : Side p K) {M : ∀ u, LocalMonoidModule N R (V.𝒦 u)}

theorem map_smul_univ {ι : Type} [Fintype ι] {W : ι → Type} [∀ u, AddCommGroup (W u)] [∀ u, Module R (W u)] (c : ι → R) (f : ∀ u, Module.End R (W u)) :
    PiTensorProduct.map (fun u => c u • f u) = (∏ u, c u) • PiTensorProduct.map f := by ext; simp [MultilinearMap.map_smul_univ]

variable (N) in
theorem exists_sec : ∃ s : (∀ u, GL (Fin N) (V.𝒦 u)) →* GA K N, Continuous s ∧ ∀ u x, V.loc u (s x) = x u := by
  have this (t : Finset V.ι) : ∃ s : (∀ u, GL (Fin N) (V.𝒦 u)) →* GA K N, Continuous s ∧ ∀ u x, V.loc u (s x) = if u ∈ t then x u else 1 := by
    induction t using Finset.induction with
    | empty => exact ⟨1, continuous_const, by simp⟩
    | insert v t n ih =>
      obtain ⟨s, c, e⟩ := ih
      refine ⟨.mk' (fun x => V.inc v (x v) * s x) fun x y => ?_, ((V.continuous_inc v).comp (continuous_apply v)).mul c, fun u x => ?_⟩
      · rw [Pi.mul_apply, V.inc_mul, s.map_mul]; exact Commute.mul_mul_mul_comm (V.inc_comm ((e v x).trans (if_neg n)) _) ..
      · obtain rfl | k := eq_or_ne u v
        · simp [e, n]
        · simp [e, k, V.loc_inc_ne k]
  simpa only [Finset.mem_univ, if_true] using this .univ

theorem part_mem_borel_iff₂ {g : GA K N} : part V.set g ∈ BorelIwasawa.borel₂ N K ↔ ∀ u, V.loc u g ∈ IwAux.borel₂ N (V.𝒦 u) := by
  have k (i j) (l : j < i) : (part V.set g).val i j = 0 ↔ ∀ u, V.π u (g.val i j) = 0 := by
    have e (v) : ev v ((part V.set g).val i j) = if v ∈ V.set then ev v (g.val i j) else 0 := (congrFun₂ (map_part V.set v g) i j).trans (by split_ifs <;> simp [l.ne'])
    simp only [V.ker]
    exact ⟨fun z u => by simpa [z] using (e (V.pl u)).symm, fun z => ArtinSoluble.Z.K.Ad.ev_ext fun v => by rw [e, map_zero]; exact ite_eq_right_iff.2 fun ⟨u, e⟩ => e ▸ z u⟩
  exact ⟨fun h u i j l => (k i j l).1 (h l) u, fun h i j l => (k i j l).2 fun u => h u l⟩

theorem mem_ind (h : V.Good M) {J : Subgroup (GA K N)} (hJ : ∀ g, g ∈ J ↔ ∀ u, V.loc u g ∈ iwahoriSubgroup₈ _ N) {A : GA K N → Module.End R (⨂[R] u, (M u).M)}
    (hA : ∀ j ∈ J, A j = PiTensorProduct.map fun u => (M u).A (V.loc u j)) : (∀ᶠ g in 𝓝 1, A g = 1) ∧ ∀ f, f ∈ indSub {b : GA K N × V.J N × R | part V.set b.1 = b.2.1 ∧ b.2.2 = 1} (V.rep M) ↔
    (∀ j ∈ J, ∀ g, f (g * j) = A j (f g)) ∧ ∃ C : Set (GA K N), IsCompact C ∧ ∀ g, f g ≠ 0 → ∃ c ∈ C, ∃ j ∈ J, c * j = g := by
  have o : ∀ᶠ g in 𝓝 1, g ∈ J ∧ A g = 1 := by
    choose n k using h.smooth
    filter_upwards [eventually_all.2 fun u => ((V.continuous_loc (N := N) u).tendsto' 1 1 (map_one _)).eventually_mem (basis_lev.mem (n u))] with g m
    have a := (hJ g).2 fun u => lev_le (m u)
    exact ⟨a, by simp only [hA g a, k _ _ (m _), PiTensorProduct.map_one]⟩
  have mJ (g) := V.part_mem_J.trans (hJ g).symm
  refine ⟨o.mono fun _ => And.right, fun f => ⟨fun m => ⟨fun j a g => ?_, m.2.2.imp fun C k => ⟨k.1, fun g ne => ?_⟩⟩, fun ⟨e, C, c, k⟩ => ⟨fun b m g => ?_, ?_, C, c, fun g z => by_contra fun ne => ?_⟩⟩⟩
  · rw [← congrFun (((h.exists_iff (φ := f)).1 ⟨⟨f, m⟩, rfl⟩).1 j ((hJ j).1 a)), V.rightTranslate_apply₇, mul_inv_cancel_right, hA j a]
  · obtain ⟨b, a, e⟩ := not_forall₂.1 (mt (k.2 g) ne)
    exact ⟨_, not_not.1 e, _, inv_mem ((mJ b.1).1 (a.1 ▸ b.2.1.2)), mul_inv_cancel_right ..⟩
  · have a := inv_mem ((mJ b.1).1 (m.1 ▸ b.2.1.2))
    rw [m.2, one_smul, h.rep_apply, ← m.1]
    simpa [hA _ a, V.loc_part] using (e _ a (g * b.1)).symm
  · have s : ∀ᶠ x in 𝓝 1, ∀ c ∈ C, f (x * c) = f c := c.eventually_forall_of_forall_eventually fun c _ =>
      ((Continuous.tendsto' (f := fun x : GA K N × GA K N => x.2⁻¹ * (x.1 * x.2)) (by fun_prop) (1, c) 1 (by simp)).eventually o).mono fun x h => by simpa [h.2] using e _ h.1 x.2
    replace s : ∀ᶠ x in 𝓝 1, ∀ g, f g ≠ 0 → f (x * g) = f g := s.mono fun x h g ne => by
      obtain ⟨c, a, j, b, rfl⟩ := k g ne
      rw [← mul_assoc, e j b, e j b, h c a]
    filter_upwards [s, (continuous_inv.tendsto' (1 : GA K N) 1 inv_one).eventually s] with x a b g
    replace b := b (x * g)
    rw [inv_mul_cancel_left] at b
    exact by_contra fun n => n ((not_imp_comm.1 b (Ne.symm n)).trans (not_imp_comm.1 (a g) n).symm)
  · obtain ⟨c, a, j, b, rfl⟩ := k g ne
    exact z (j⁻¹, ⟨_, (mJ _).2 (inv_mem b)⟩, 1) ⟨rfl, rfl⟩ (by simpa)

theorem sum_rev (j : Fin N) : (N - j).choose 2 = ∑ i ∈ .Ici j, i.rev.1 := by
  rw [Nat.choose_two_right, ← Finset.sum_range_id]
  exact (Finset.sum_bij (fun i _ => i.rev.1) (by simp; omega) (by simp; omega)
    (fun k m => have := Finset.mem_range.1 m; ⟨⟨N - (k + 1), by omega⟩, by simp [Fin.le_def]; omega⟩) fun _ _ => rfl).symm

variable [Algebra ℤ_[p] R]

theorem mem_ps (δ : Fin N → (Af K)ˣ →* Rˣ) {T} {B : Subgroup (GA K N)} (hB : ∀ g, g ∈ B ↔ part T g ∈ BorelIwasawa.borel₂ N K) :
    ∃ χ : B →* R, (∀ b : B, ∃ t, X.IsTri (part T b.1) t ∧ χ b = X.wt T δ t) ∧
    ∀ φ : GA K N → R, φ ∈ indSub (psRel X T δ) (.trivial R Unit R) ↔ (∀ (b : B) g, φ (g * b) = χ b * φ g) ∧ ∀ᶠ x in 𝓝 1, ∀ g, φ (x * g) = φ g := by
  obtain ⟨τ, h⟩ : ∃ τ : B →* Fin N → (Af K)ˣ, ∀ b, τ b = BorelIwasawa.tor X ⟨_, (hB _).1 b.2⟩ := ⟨(BorelIwasawa.tor X).comp (((part T).comp B.subtype).codRestrict _ fun b => (hB _).1 b.2), fun _ => rfl⟩
  have tri (b : B) : X.IsTri (part T b.1) (τ b) := (BorelIwasawa.isTri_iff_tor X).2 ⟨_, (h b).symm⟩
  have mem (b : B) : (b.1, (), (X.wt T δ (τ b))⁻¹.val) ∈ psRel X T δ := ⟨_, tri b, rfl⟩
  refine ⟨(Units.coeHom R).comp ((X.wt T δ).comp τ), fun b => ⟨_, tri b, rfl⟩, fun φ => ⟨fun m => ⟨fun b g => (Units.inv_mul_eq_iff_eq_mul _).1 (m.1 _ (mem b) g), m.2.1⟩,
    fun m => ⟨fun b ⟨t, a, e⟩ g => ?_, m.2, _, isCompact_cong (p := 1), fun g z => ?_⟩⟩⟩
  · obtain ⟨k, rfl⟩ := (BorelIwasawa.isTri_iff_tor X).1 a
    rw [e, m.1 ⟨_, (hB _).2 k⟩, ← h ⟨_, (hB _).2 k⟩]; exact Units.inv_mul_cancel_left ..
  · obtain ⟨b, a, e⟩ := BorelIwasawa.iwasawa g
    exact (z _ (mem ⟨b, (hB b).2 (BorelIwasawa.part_mem_borel a T)⟩) e).elim

set_option maxHeartbeats 800000 in
theorem of_lAct (h : V.Good M) {k j δ a} (io : V.IsOrd (R := R) 𝒱 k j X δ a) (γ : ∀ u, Geo (GL (Fin N) (V.𝒦 u)) (Fin N)) (gJ : ∀ u, (γ u).J = iwahoriSubgroup₈ _ N) (gB : ∀ u, (γ u).B = IwAux.borel₂ N _)
    (gt : ∀ u n, (γ u).t n = tt n (V.ϖ u)) (m : V.ι → ℤ) (l : ∀ u, ∃ A lam, NormalisedRowAction (V.q u) (V.ϖ u) 𝒱 (γ u) (k u) (j u) (a u) (m u) (M u).A A lam) {w : R}
    (dm : ∏ u, (m u : R) ∣ w) (dx : ∀ u, ∏ i, V.ordRoots 𝒱 a u i ∣ w) :
    ∃ f : V.test M 0 (V.ordRoots 𝒱 a) ⟶ one.obj (Sh.ps X V.set δ), IsIsogenyQuasiIsoUpToScalar (w * (w * (w * w) ^ 2 ^ Fintype.card (V.ι × Fin N))) f := by
  choose A lam l using l
  obtain ⟨s, cs, hs⟩ := exists_sec N V
  obtain ⟨Γ, hJ, hB, ht, hD⟩ := Geo.pi γ V.loc V.continuous_loc s cs hs
  simp only [gJ, gB] at hJ hB
  obtain ⟨χ, hχ, ps⟩ := mem_ps X δ fun g => (hB g).trans (part_mem_borel_iff₂ V).symm
  obtain ⟨B, dB⟩ : ∃ B : (V.ι × Fin N → ℕ) → GA K N → Module.End R (⨂[R] u, (M u).M), ∀ n g, B n g = PiTensorProduct.map fun u => A u (curry n u) (V.loc u g) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : (⨂[R] u, (M u).M) →ₗ[R] R, ∀ r, Λ (PiTensorProduct.tprod R r) = ∏ u, lam u (r u) :=
    ⟨PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra R V.ι R).compLinearMap lam), by simp⟩
  have eq {n g} (d : g ∈ Γ.D n) : (PiTensorProduct.map fun u => (M u).A (V.loc u g)) = (∏ u, ∏ i, (V.q u ^ 𝒱.hw i * a u i : R) ^ ord (curry n u) i) • B n g := by
    rw [dB, ← map_smul_univ]; exact congrArg _ (funext fun u => (l u).eq ((hD ..).1 d u))
  obtain ⟨o, mem⟩ := mem_ind V h hJ (A := B 0) fun g m => by simp [eq (Γ.zero.2 m), ord]
  have mul {n m x y} (hx : x ∈ Γ.D n) (hy : y ∈ Γ.D m) (r) : B (n + m) (x * y) r = B m y (B n x r) := by
    rw [← Module.End.mul_apply, dB, dB, dB, ← PiTensorProduct.map_mul]
    exact congrArg (PiTensorProduct.map · r) (funext fun u => map_mul (V.loc u) x y ▸ (l u).mul ((hD ..).1 hx u) ((hD ..).1 hy u))
  have hw (n) (b : Γ.B) (m : (Γ.t n)⁻¹ * b ∈ Γ.J) : Λ ∘ₗ B n b = χ b • Λ := by
    obtain ⟨t, tri, e⟩ := hχ b
    have d (u i) := norm_of (F := V.𝒦 u) (n := curry n u) (ϖ := V.ϖ u) (b := V.loc u b.1) (i := i) (by rw [← gt, ← ht, ← map_inv, ← map_mul]; exact norm_diag ((hJ _).1 m u) i)
    have := io _ t tri fun u i => ord (curry n u) i
    simp only [V.loc_part, Set.mem_range_self, if_true, zpow_natCast] at this
    ext r
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.smul_apply, dB, PiTensorProduct.map_tprod, hΛ, e, this d, smul_eq_mul, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun u _ => (l u).hw ((hD n b).1 ⟨1, one_mem _, _, m, by simp⟩ u) ((hB b).1 b.2 u) (d u) _
  obtain ⟨α, rfl, rfl, rfl⟩ : ∃ α : Act Γ (indSub {b : GA K N × V.J N × R | part V.set b.1 = b.2.1 ∧ b.2.2 = 1} (V.rep M)), α.A = B ∧ α.lam = Λ ∧ α.χ = χ :=
    ⟨⟨B, o, mul, mem _, Λ, χ, fun n b m => LinearMap.congr_fun (hw n b m)⟩, rfl, rfl, rfl⟩
  obtain ⟨r, e⟩ := exists_eq_mul_left_of_dvd dm
  refine α.main (c := fun x => ∏ i ∈ .Ici x.2, V.ordRoots 𝒱 a x.1 i) ps (fun x => (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)).trans (dx _)) (V.op M 0 _) (fun (u, i) f => ?_) ?_ ?_
  · suffices (V.hecke M u (.U N (V.ϖ u) i)).hom f = (∏ i ∈ .Ici i, (V.q u ^ 𝒱.hw i * a u i : R)) • α.U (Pi.single (u, i) 1) f by
      change (p ^ (0 * (N - i)) * V.q u ^ (N - i).choose 2) • (V.hecke M u (.U N (V.ϖ u) i)).hom f - (∏ i ∈ .Ici i, V.ordRoots 𝒱 a u i) • f = _
      simp only [this, sum_rev, Places.ordRoots, pow_add, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; module
    have on (x) : ord (curry (Pi.single (u, i) 1) u) x = if i ≤ x then 1 else 0 := by simp [ord, Pi.single_apply]
    have off (v) (ne : v ≠ u) : curry (Pi.single (u, i) 1 : V.ι × Fin N → ℕ) v = 0 := by ext; simp [ne]
    generalize (Pi.single (u, i) 1 : V.ι × Fin N → ℕ) = n at on off
    have t : (γ u).t (curry n u) = dg N i (V.ϖ u) := Units.ext (by rw [gt, tt_val, IwAux.stepDiagonal_val]; simp only [on, Fin.le_def, ← not_lt, ite_not, pow_ite, pow_zero, pow_one]; rfl)
    obtain ⟨_, r, hr⟩ := exists_reps (dg N i (V.ϖ u))
    have d (x) : V.inc u (dg N i (V.ϖ u) * (r x).1) ∈ Γ.D n := (hD ..).2 fun v => by
      obtain rfl | ne := eq_or_ne v u
      · rw [V.loc_inc, ← t]; exact (Geo.right _ ((gJ v).ge (r x).2)).2 (Geo.t_mem ..)
      · rw [V.loc_inc_ne ne, off v ne, Geo.zero]; exact one_mem _
    have le := Places.Good.ϖ_le (V := V) u
    refine Subtype.ext (((h.hecke_eq_op_rightTranslate (h.act u) (IwahoriModuleEnd.U_mem le) f).trans ((h.isAct (h.act u)).op_T (h.fixed f) (stepDiagonal_mem_monoid le) r hr)).trans (funext fun g => ?_))
    rw [Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, α.U_eq _ d, Finset.smul_sum]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [V.rightTranslate_apply₇, eq (d x), Fintype.prod_eq_single u fun v ne => by rw [off v ne]; simp [ord]]
      simp only [on, pow_ite, pow_zero, pow_one, ← Finset.prod_filter, Finset.filter_le_eq_Ici]; rfl
    intro y m
    rw [hD] at m
    obtain ⟨b, hb, c, hc, e⟩ := m u
    rw [gJ] at hb hc
    refine (existsUnique_congr fun x => ?_).1 (hr c hc)
    rw [hJ, ← and_forall_ne u, and_iff_left fun v ne => ?_]
    · simp only [map_mul, map_inv, V.loc_inc, ← e, t, mul_assoc, mul_mem_cancel_left hb]
    · simpa only [map_mul, map_inv, V.loc_inc_ne ne, inv_one, mul_one, off v ne, Geo.zero, gJ] using m v
  · choose x hx using fun u => (l u).onto
    exact ⟨r • PiTensorProduct.tprod R x, by simp only [map_smul, hΛ, hx, e, smul_eq_mul]⟩
  · choose n x hx using fun u => (l u).inj
    have : (∏ u, (m u : R)) • α.A (uncurry n) (Γ.t (uncurry n)) = α.lam.smulRight (PiTensorProduct.tprod R x) := by
      rw [dB, ← map_smul_univ]; ext r
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.smul_apply, PiTensorProduct.map_tprod, ht, Function.curry_uncurry, hx, LinearMap.smulRight_apply, hΛ, MultilinearMap.map_smul_univ]
    exact ⟨uncurry n, fun y z => by rw [e, mul_smul, ← LinearMap.smul_apply, this, LinearMap.smulRight_apply, z, zero_smul, smul_zero]⟩

theorem ordinary (k : V.ι → ℤ) : ∃ c : ℕ, ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R], IsNilpotent (p : R) → ∀ (j : ∀ u, NormalClosureIntegers (V.𝒦 u) →+* R) δ a, V.IsOrd 𝒱 k j X δ a →
    ∃ f : V.test (V.alg 𝒱 k j) 0 (V.ordRoots 𝒱 a) ⟶ one.obj (Sh.ps X V.set δ), IsIsogenyQuasiIsoUpToScalar ((p : R) ^ c) f := by
  choose γ gJ gB gt using fun u => geo (N := N) (V.unif u)
  choose m ne l using fun u => exists_lAct 𝒱 (V.unif u) (gJ u) (gt u)
  have ev (x : ℤ_[p]) (ne : x ≠ 0) : ∀ᶠ c in atTop, x ∣ p ^ c := eventually_atTop.2 <|
    (IsDiscreteValuationRing.associated_pow_irreducible ne PadicInt.irreducible_p).imp fun _ h _ le => h.dvd.trans (pow_dvd_pow _ le)
  obtain ⟨c, dm, dx⟩ := ((ev (∏ u, (m u : ℤ_[p])) (by simpa [Finset.prod_eq_zero_iff])).and
    (eventually_all.2 fun u => ev (∏ i, (V.q u : ℤ_[p]) ^ (𝒱.hw i + i.rev)) (by simp [Finset.prod_eq_zero_iff, q_ne (V.unif u)]))).exists
  refine ⟨c + (c + (c + c) * 2 ^ Fintype.card (V.ι × Fin N)), fun R _ _ nil j δ a io => ?_⟩
  simp only [pow_add, pow_mul]
  refine of_lAct V 𝒱 X (V.good_alg 𝒱 k j nil) io γ gJ gB gt m (fun u => l u nil ..) (by simpa using map_dvd (algebraMap _ R) dm) fun u => ?_
  exact (Finset.prod_dvd_prod_of_dvd _ (fun i => (V.q u : R) ^ (𝒱.hw i + i.rev)) fun i _ => Units.mul_right_dvd.2 dvd_rfl).trans (by simpa using map_dvd (algebraMap _ R) (dx u))

theorem roots_dvd (gap : ∀ i i', 𝒱.wt i + 1 ≠ 𝒱.wt i') : ∃ b : ℕ, ∀ (R : Type) [CommRing R], IsNilpotent (p : R) → ∀ (a : V.ι → Fin N → Rˣ) u i',
    V.ordRoots 𝒱 a u i' ∣ p ^ b ∧ ∀ i, V.q u * V.ordRoots 𝒱 a u i - V.ordRoots 𝒱 a u i' ∣ p ^ b := by
  choose f hf using fun u => q_eq (V.unif u)
  obtain ⟨b, le⟩ := Finite.exists_le fun x : V.ι × Fin N => (f x.1 + 1) * (𝒱.hw x.2 + x.2.rev)
  refine ⟨b, fun R _ nil a u i' => ?_⟩
  have d : (V.q u : R) ^ (𝒱.hw i' + i'.rev) ∣ p ^ b := by rw [hf, Nat.cast_pow, ← pow_mul]; exact pow_dvd_pow _ (le (u, i'))
  replace nil : IsNilpotent (V.q u : R) := by rw [hf, Nat.cast_pow]; exact nil.pow_succ _
  have key {n m : ℕ} (l : n < m) (x y : Rˣ) : (V.q u ^ n * x - V.q u ^ m * y : R) ∣ V.q u ^ n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt l
    convert (((Commute.all _ (-y : R)).isNilpotent_mul_right (nil.pow_succ m)).isUnit_add_left_of_commute x.isUnit (.all ..)).mul_right_dvd.2 (dvd_refl (V.q u ^ n : R)) using 1
    rw [Nat.succ_eq_add_one]; ring
  refine ⟨Units.mul_right_dvd.2 d, fun i => .trans ?_ d⟩
  rw [Places.ordRoots, ← mul_assoc, ← pow_succ']
  obtain l | l : 𝒱.hw i + i.rev + 1 < 𝒱.hw i' + i'.rev ∨ 𝒱.hw i' + i'.rev < 𝒱.hw i + i.rev + 1 := by
    have := gap i i'; have := 𝒱.highestWeightEq i; have := 𝒱.highestWeightEq i'; simp only [Fin.val_rev]; omega
  · exact (key l _ _).trans (pow_dvd_pow _ l.le)
  · rw [← neg_sub, neg_dvd]; exact key l _ _

end ArtinAllFields.EF.An.OrdinaryResolution
