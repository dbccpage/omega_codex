import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.Defs
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.Pullback
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.DirectImage
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.VarietyConstructions

namespace ArthurParameters.Tower

open CategoryTheory RamanujanBound Variety Spectator Function Filter

noncomputable section

variable {k : Type} [Field k] {q : ℕ} {X : Variety k}

theorem local_withIrr {Y : Variety k} (J : Ideal Y.A) [Y.Homog J] (fg : J.FG) (le : Y.irr ≤ J.radical) {t : Y.A} (h : ∀ a ∈ J, t * a ∈ Y.irr)
    (M : Type) [AddCommGroup M] [Module Y.A M] (i : ℕ) :
    let ψ : Map Y (Y.withIrr J fg) := ⟨.id _, .id _, id, le.trans (Ideal.radical_mono (Ideal.map_id J).ge)⟩
    (∀ c, ψ.mapH i (LinearMap.id (R := Y.A) (M := M)) c = 0 → ∃ n : ℕ, (show (Y.withIrr J fg).A from t) ^ n • c = 0) ∧
      ∀ c, ∃ (n : ℕ) (b : _), ψ.mapH i (LinearMap.id (R := Y.A) (M := M)) b = t ^ n • c := by
  intro ψ
  obtain ⟨L, _, _, f, bij, inj, surj⟩ : ∃ (L : Type) (_ : AddCommGroup L) (_ : Module Y.A L) (f : M →ₗ[Y.A] L), Bijective (fun m : L => t • m) ∧
      (∀ m, f m = 0 → ∃ a ∈ Submonoid.powers t, a • m = 0) ∧ ∀ n, ∃ a ∈ Submonoid.powers t, ∃ m, f m = a • n :=
    ⟨_, _, _, LocalizedModule.mkLinearMap (.powers t) M, smul_bijective_away .., fun m e => let ⟨a, h⟩ := (IsLocalizedModule.eq_zero_iff (.powers t) _).1 e; ⟨a, a.2, h⟩,
      fun n => let ⟨⟨m, a⟩, h⟩ := IsLocalizedModule.surj (.powers t) (LocalizedModule.mkLinearMap (.powers t) M) n; ⟨a, a.2, m, h.symm⟩⟩
  have b := (ψ.tight_of_unit bij fun P _ n l => (Ideal.map_id J).trans_le fun a m => (P.2.mem_or_mem (l (h a m))).resolve_left n).bijective
    (LinearMap.id (R := Y.A) (M := L)) bijective_id i
  have nat := ψ.mapH_natural (i := i) (LinearMap.id (R := Y.A) (M := M)) (LinearMap.id (R := Y.A) (M := L)) f f fun _ => rfl
  have loc := mapH_local (X := Y.withIrr J fg) (.powers t) (f := f) inj surj i
  refine ⟨fun c z => ?_, fun c => ?_⟩
  · obtain ⟨_, ⟨n, rfl⟩, e⟩ := loc.1 c (b.1 (((nat c).trans (congrArg _ z)).trans ((map_zero _).trans (map_zero _).symm)))
    exact ⟨n, e⟩
  obtain ⟨d, hd⟩ := b.2 (Y.mapH i f c)
  obtain ⟨_, ⟨n, rfl⟩, a, e⟩ := loc.2 d
  obtain ⟨_, ⟨m, rfl⟩, z⟩ := (mapH_local (X := Y) (.powers t) inj surj i).1 (ψ.mapH i (LinearMap.id (R := Y.A) (M := M)) a - t ^ n • c) (by
    rw [map_sub, sub_eq_zero, map_smul, ← hd]; exact (nat a).symm.trans ((congrArg _ e).trans (LinearMap.map_smulₛₗ (ψ.mapH i (LinearMap.id (R := Y.A) (M := L))) _ d)))
  rw [smul_sub, sub_eq_zero, smul_smul, ← pow_add] at z
  exact ⟨m + n, (show (Y.withIrr J fg).A from t ^ m) • a, (map_smulₛₗ ..).trans z⟩

variable (X) in
def elementT (l : Fin (q + 1)) : (X.prod (base k q)).A := (X.snd (base k q)).ring (MvPolynomial.X l)

theorem baseCoordinate_pow_mem_deg (l : Fin (q + 1)) (n : ℕ) : elementT X l ^ n ∈ (X.prod (base k q)).deg (0, (n : ℤ)) := by
  convert! (X.prod (base k q)).pow_mem ((X.snd (base k q)).map_mem (MvPolynomial.isWeightedHomogeneous_X k (fun _ => (1 : ℤ)) l)) n using 2
  exact Prod.ext (nsmul_zero n).symm (nsmul_one (A := ℤ) n).symm

theorem irr_base : (base k q).irr = Ideal.span (.range (MvPolynomial.X : _ → MvPolynomial (Fin (q + 1)) k)) :=
  show ∏ _ : Unit, Ideal.span (MvPolynomial.X '' .univ) = (Ideal.span (.range MvPolynomial.X) : Ideal (MvPolynomial (Fin (q + 1)) k)) by simp

theorem irr_le_span_baseCoordinate : (X.prod (base k q)).irr ≤ Ideal.span (.range (elementT X)) :=
  Ideal.mul_le_inf.trans (inf_le_right.trans (Ideal.map_le_iff_le_comap.2 (irr_base.trans_le (Ideal.span_le.2 (Set.range_subset_iff.2 fun l => Ideal.subset_span ⟨l, rfl⟩)))))

variable (M : (X.prod (base k q)).Mod) {N : (X.prod (base k q)).Mod} {g : X.G} {a b j : ℤ} {i : ℕ}

def slice (j : ℤ) : X.Mod := (X.fst (base k q)).push (M.twist (0, j))

def inc (j : ℤ) : slice M j →ₛₗ[(X.fst (base k q)).ring] M := (X.fst (base k q)).fromPush (M.twist (0, j))

theorem inc_injective (j) : Injective (inc M j) := (X.fst (base k q)).fromPush_injective (M.twist (0, j)) fun _ _ => congrArg Prod.fst

theorem inc_bijOn (j g) : Set.BijOn (inc M j) ((slice M j).deg g) (M.deg (g, j)) :=
  Prod.fst_add_snd ((g, j) : X.G × ℤ) ▸ (X.fst (base k q)).bijOn_fromPush (M.twist (0, j)) g

variable {M}

def Moves (u : M →ₗ[(X.prod (base k q)).A] N) (a b : ℤ) : Prop := ∀ (g : X.G), ∀ m ∈ M.deg (g, a), u m ∈ N.deg (g, b)

theorem Moves.of_homDeg {u} {d : ℤ} (h : u ∈ M.homDeg N (0, d)) (a b : ℤ) (e : a + d = b := by omega) : Moves u a b :=
  fun g m hm => Mod.mem_of_eq N (h _ m hm) (Prod.ext (add_zero g) e)

theorem exists_toSlice {A : X.Mod} (u : A →ₛₗ[(X.fst (base k q)).ring] N) (h : ∀ g, ∀ m ∈ A.deg g, u m ∈ N.deg (g, b)) :
    ∃ v : A ⟶ slice N b, ∀ m, inc N b (v m) = u m :=
  (X.fst (base k q)).exists_pushLift (N.twist (0, b)) A u fun g m hm => Mod.mem_of_eq N (h g m hm) (Prod.fst_add_snd ((g, b) : X.G × ℤ)).symm

theorem Moves.exists {u : M →ₗ[(X.prod (base k q)).A] N} (h : Moves u a b) : ∃ v : slice M a ⟶ slice N b, ∀ m, inc N b (v m) = u (inc M a m) :=
  exists_toSlice (u.comp (inc M a)) fun g _ m => h g _ ((inc_bijOn M a g).1 m)

theorem exists_inc {u} {d : ℤ} (h : u ∈ M.homDeg N (0, d)) (e : a + d = b) {y m} (w : u m = inc N b y) : ∃ x, u (inc M a x) = inc N b y := by
  let f : M.twist (0, a) ⟶ N.twist (0, b) := ⟨u, fun {g _} m => Mod.mem_of_eq N (h _ _ m) (Prod.ext (add_zero _) (e ▸ add_assoc (G := ℤ) ..))⟩
  obtain ⟨x, rfl⟩ := ((X.fst (base k q)).pushMap_exact (u := f) (v := Mod.toQuot _ f.hom.range) (LinearMap.exact_map_mkQ_range _) y).1
    ((X.fst (base k q)).fromPush_injective _ (fun _ _ => congrArg Prod.fst) (((X.fst (base k q)).fromPush_pushMap ..).trans
      (((Submodule.Quotient.mk_eq_zero f.hom.range).2 ⟨m, w⟩).trans (map_zero _).symm)))
  exact ⟨x, ((X.fst (base k q)).fromPush_pushMap f x).symm⟩

variable (M)

theorem exists_mul (l : Fin (q + 1)) (n : ℕ) (e : a + n = b) : ∃ v : slice M a ⟶ slice M b, ∀ m, inc M b (v m) = elementT X l ^ n • inc M a m :=
  (Moves.of_homDeg (u := LinearMap.lsmul _ M (elementT X l ^ n)) (fun _ _ m => M.smul_mem' (baseCoordinate_pow_mem_deg l n) m (add_comm ..)) a b e).exists

def mul (l : Fin (q + 1)) (n : ℕ) (e : a + n = b) : slice M a →ₗ[X.A] slice M b := (exists_mul M l n e).choose.hom

theorem inc_mul (l n) (e : a + (n : ℕ) = b) (m) : inc M b (mul M l n e m) = elementT X l ^ n • inc M a m := (exists_mul M l n e).choose_spec m

abbrev edge (j : ℤ) (i : ℕ) := (X.fst (base k q)).mapH i (inc M j)

theorem edge_mem {c} (h : c ∈ ((slice M j).H i).deg g) : edge M j i c ∈ (M.H i).deg (g, j) :=
  (X.fst (base k q)).mapH_mem_of_degree_shift (d := fun g => (g, j)) (fun _ _ => Prod.ext rfl (add_zero j).symm) _ (fun g => (inc_bijOn M j g).1) h

theorem edge_mul (l n) (e : a + (n : ℕ) = b) (c) : edge M b i (X.mapH i (mul M l n e) c) = elementT X l ^ n • edge M a i c :=
  (Map.mapH_natural _ _ _ _ (LinearMap.lsmul _ M (elementT X l ^ n)) (inc_mul M l n e) c).trans (mapH_lsmul ..)

theorem edge_local (l) (j i g) :
    (∀ c ∈ ((slice M j).H i).deg g, edge M j i c = 0 → ∀ᶠ n in atTop, X.mapH i (mul M l n rfl) c = 0) ∧
    ∀ c ∈ (M.H i).deg (g, j), ∀ᶠ n : ℕ in atTop, ∃ b, edge M (j + n) i b = elementT X l ^ n • c := by
  let f := X.fst (base k q)
  let Y := (X.prod (base k q)).withIrr (X.irr.map f.ring) (X.irr_fg.map _)
  let φ : Map Y X := ⟨f.ring, f.deg, f.map_mem, Ideal.le_radical⟩
  let ψ : Map (X.prod (base k q)) Y := ⟨.id _, .id _, id, f.irr_le.trans (Ideal.radical_mono (Ideal.map_id _).ge)⟩
  let N : Y.Mod := { M with }
  let t : Y.A := elementT X l
  let u : N →ₛₗ[ψ.ring] M := LinearMap.id (R := (X.prod (base k q)).A) (M := M)
  let v j : slice M j →ₛₗ[φ.ring] N := inc M j
  obtain ⟨inj, surj⟩ : (∀ c, ψ.mapH i u c = 0 → ∃ n : ℕ, t ^ n • c = 0) ∧ ∀ c, ∃ (n : ℕ) (b : _), ψ.mapH i u b = elementT X l ^ n • c :=
    local_withIrr (X.irr.map f.ring) (X.irr_fg.map _) f.irr_le (t := elementT X l)
      (fun a m => mul_comm a _ ▸ Ideal.mul_mem_mul m (Ideal.mem_map_of_mem _ (irr_base.ge (Ideal.subset_span ⟨l, rfl⟩)))) M i
  have comp j c : ψ.mapH i u (φ.mapH i (v j) c) = edge M j i c := φ.mapH_mapH ψ f (fun _ => rfl) _ _ _ (fun _ => rfl) c
  have bij (j : ℤ) : Set.BijOn (φ.mapH i (v j)) (((slice M j).H i).deg g) ((N.H i).deg (g, j)) := by
    convert! φ.mapH_bijOn Ideal.le_radical (M := slice M j) (N := N.twist (0, j)) (v j) (f.bijOn_fromPush (M.twist (0, j))) i g using 2
    exact ((N.cohomologyDegreePart_twist ..).trans (congrArg (N.cohomologyDegreePart i) (Prod.fst_add_snd ((g, j) : X.G × ℤ)))).symm
  refine ⟨fun c m z => ?_, fun c m => ?_⟩
  · obtain ⟨n, z⟩ := inj _ ((comp j c).trans z)
    filter_upwards [eventually_ge_atTop n] with n' le
    refine (bij _).injOn ((Mod.mapH (exists_mul M l n' rfl).choose i).map_mem m) (zero_mem _) ?_
    refine (φ.mapH_natural (v j) _ _ (LinearMap.lsmul _ N (t ^ n')) (inc_mul M l n' rfl) c).trans ?_
    rw [mapH_lsmul, ← pow_sub_mul_pow _ le, mul_smul, z, smul_zero, map_zero]
  · obtain ⟨n, b, e⟩ := surj c
    filter_upwards [eventually_ge_atTop n] with n' le
    obtain ⟨a, -, w⟩ := (bij (j + n')).surjOn ((N.H i).proj_mem _ (t ^ (n' - n) • b))
    refine ⟨a, (comp ..).symm.trans ((congrArg _ w).trans (((N.H i).proj_comm (M.H i) (ψ.mapH i u) (e := id) injective_id
      (fun _ _ => ψ.mapH_mem (M := N) (N := M) u fun _ _ => id) _ _).symm.trans ?_))⟩
    have : ψ.mapH i u (t ^ (n' - n) • b) = elementT X l ^ n' • c := by rw [map_smulₛₗ, e, ← pow_sub_mul_pow (elementT X l) le, mul_smul]; rfl
    exact (congrArg _ this).trans ((M.H i).proj_of_mem ((M.H i).smul_mem' (baseCoordinate_pow_mem_deg l n') m (Prod.ext (zero_add g) (add_comm (n' : ℤ) j))))

variable (n : ℕ)

def powers : M ⟶ Mod.pi fun _ : Fin (q + 1) => M.twist (0, (n : ℤ)) :=
  ⟨.pi fun l => LinearMap.lsmul _ M (elementT X l ^ n), fun m l _ => M.smul_mem' (baseCoordinate_pow_mem_deg l n) m (add_comm ..)⟩

def next : (X.prod (base k q)).Mod := Mod.coker (powers M n)

def toNext (l : Fin (q + 1)) : M →ₗ[(X.prod (base k q)).A] next M n := (powers M n).hom.range.mkQ ∘ₗ LinearMap.single _ (fun _ => M) l

theorem sum_toNext (y : Fin (q + 1) → M) : ∑ l, toNext M n l (y l) = (powers M n).hom.range.mkQ y :=
  (map_sum (powers M n).hom.range.mkQ ..).symm.trans (congrArg _ (Finset.univ_sum_single y))

theorem moves_toNext (l) (j : ℤ) : Moves (toNext M n l) (j + n) j := fun g m h => ⟨Pi.single l m, fun l' _ => by
  obtain rfl | ne := eq_or_ne l' l
  · rw [Pi.single_eq_same]; exact Mod.mem_of_eq M h (Prod.ext (add_zero g).symm rfl)
  · rw [Pi.single_eq_of_ne ne]; exact zero_mem _, rfl⟩

def down (j : ℤ) (l : Fin (q + 1)) : slice M (j + n) →ₗ[X.A] slice (next M n) j := (moves_toNext M n l j).exists.choose.hom

theorem inc_down (j l m) : inc _ j (down M n j l m) = toNext M n l (inc M _ m) := (moves_toNext M n l j).exists.choose_spec m

theorem down_surjective (j x) : ∃ y : Fin (q + 1) → _, ∑ l, down M n j l (y l) = x := by
  obtain ⟨m, e⟩ := (powers M n).hom.range.mkQ_surjective (inc (next M n) j x)
  obtain ⟨y, e⟩ := exists_inc (M := Mod.pi fun _ : Fin (q + 1) => M.twist (0, (n : ℤ))) (N := next M n) (u := (powers M n).hom.range.mkQ) (d := 0)
    (fun g m h => Mod.mem_of_eq (next M n) ⟨m, h, rfl⟩ (add_zero g).symm) (add_zero j) e
  choose v h using fun l => Moves.exists (M := Mod.pi fun _ : Fin (q + 1) => M.twist (0, (n : ℤ))) (N := M) (u := .proj l) (a := j) (b := j + n)
    fun g m h => Mod.mem_of_eq M (h l trivial) (Prod.ext (add_zero g) rfl)
  exact ⟨fun l => v l y, inc_injective _ j (by simp only [map_sum, inc_down, h]; exact (sum_toNext ..).trans e)⟩

theorem down_exact (j) (y : Fin (q + 1) → _) : ∑ l, down M n j l (y l) = 0 ↔ ∃ x, ∀ l, mul M l n rfl x = y l := by
  rw [← map_eq_zero_iff _ (inc_injective _ j)]
  simp only [map_sum, inc_down, ← (inc_injective M _).eq_iff, inc_mul]
  refine (sum_toNext ..).congr_left.trans ((Submodule.Quotient.mk_eq_zero _).trans ⟨fun ⟨m, e⟩ => ?_, fun ⟨x, e⟩ => ⟨_, funext e⟩⟩)
  choose v h using fun l => Moves.exists (M := M) (N := Mod.pi fun _ : Fin (q + 1) => M.twist (0, (n : ℤ))) (u := .single _ (fun _ => M) l) (a := j + n) (b := j)
    fun g m h l' _ => by
      change Pi.single (M := fun _ => M) l m l' ∈ _
      obtain rfl | ne := eq_or_ne l' l
      · rw [Pi.single_eq_same]; exact Mod.mem_of_eq M h (Prod.ext (add_zero g).symm rfl)
      · rw [Pi.single_eq_of_ne ne]; exact zero_mem _
  have w : inc _ j (∑ l, v l (y l)) = fun l => inc M _ (y l) := by simp only [map_sum, h]; exact Finset.univ_sum_single _
  exact (exists_inc (u := (powers M n).hom) (d := 0) (fun g m h => Mod.mem_of_eq _ ((powers M n).map_mem h) (add_zero g).symm) (add_zero j)
    (e.trans w.symm)).imp fun _ e => congrFun (e.trans w)

theorem exists_boundary : (∀ c : (X.prod (base k q)).H 0 M, (∀ l : Fin (q + 1), elementT X l ^ n • c = 0) → c = 0) ∧ ∀ i, ∃ δ : (next M n).H i ⟶ M.H (i + 1),
    (∀ l c, δ ((X.prod (base k q)).mapH i (toNext M n l) c) = 0) ∧ ∀ c, (∀ l : Fin (q + 1), elementT X l ^ n • c = 0) → ∃ d, δ d = c := by
  have E : (X.prod (base k q)).ShortExact (powers M n).hom (Mod.toQuot _ (powers M n).hom.range).hom := .coker fun m a h =>
    (Ideal.span_le (I := Ideal.radical (LinearMap.toSpanSingleton (X.prod (base k q)).A _ m).ker)).2 (Set.range_subset_iff.2 fun l => ⟨n, Subtype.ext (congrFun m.2 l)⟩) (irr_le_span_baseCoordinate h)
  have zero {i} (c : (X.prod (base k q)).H i M) (h : ∀ l : Fin (q + 1), elementT X l ^ n • c = 0) : (X.prod (base k q)).mapH i (powers M n).hom c = 0 :=
    H_pi_eq_zero fun l => (mapH_mapH ..).trans ((mapH_lsmul ..).trans (h l))
  exact ⟨fun c h => E.injective ((zero c h).trans (map_zero _).symm), fun i => ⟨E.delta i, fun l c => (E.exact₃ i _).2 ⟨_, mapH_mapH ..⟩,
    fun c h => (E.exact₁ i c).1 (zero c h)⟩⟩

end

end ArthurParameters.Tower
