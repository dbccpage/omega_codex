import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.Crystalline
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.Uniqueness.Diagonalisation
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.Uniqueness.Socle
open scoped Matrix TensorProduct
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk GoodPositionUniqueness
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {C S ν ι n n' : Type}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [CommRing S] [Algebra C S]
  [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
variable [HasQuad K] (F : Frame K) (hp : p ≠ 2) {V : MatRep K.fixingSubgroup ν C} {h : ν → ℤ} {c : K.fixingSubgroup → Matrix ν ν C}

structure IsTan (V : MatRep K.fixingSubgroup ν C) (c : K.fixingSubgroup → Matrix ν ν C) : Prop where
  cont : Continuous c
  mul : ∀ g g', c (g * g') = V g * c g' + c g * V g'

def RowLifts (V : MatRep K.fixingSubgroup ν C) (c : K.fixingSubgroup → Matrix ν ν C) (i : ν) : Prop :=
  ∃ (k : ℕ) (y z : ν → Per p C), y ≠ 0 ∧ ∀ w j, V (weilToGalois w) i i • w.1 • y j = nrm C w ^ k • ∑ a, V (weilToGalois w) a j • y a ∧
    V (weilToGalois w) i i • w.1 • z j = nrm C w ^ k • ∑ a, (V (weilToGalois w) a j • z a + c (weilToGalois w) a j • y a)

def DeRham (V : MatRep K.fixingSubgroup ν C) (c : K.fixingSubgroup → Matrix ν ν C) (σ : Emb p K) : Prop :=
  ∀ k : ℕ, ∃ Z : Matrix ν ν (Per p C), ∀ w i j,
    F.ell C σ ^ k ∣ algebraMap C _ (c (weilToGalois w) i j) - ∑ a, (V (weilToGalois w) i a • w.1 • Z a j - V (weilToGalois w) a j • Z i a)

theorem IsTan.sub_cob (T : IsTan V c) (ct : Continuous V) (Z) : IsTan V fun g => c g - (V g * Z - Z * V g) :=
  ⟨by have := T.cont; fun_prop, fun g g' => by rw [T.mul, map_mul]; noncomm_ring⟩

theorem IsTan.entry (T : IsTan V c) (o : IsOrd V h) {d i j} (l : ∀ g, GoodPositionUniqueness.Low h d (c g)) (le : h i ≤ h j + d) (g g') :
    c (g * g') i j = V g i i * c g' i j + c g i j * V g' j j := by
  rw [T.mul, Matrix.add_apply, (low o g).left (inj o) (l g') le, (low o g').right (inj o) (l g) le]

theorem DeRham.sub_cob {σ} (d : DeRham F V c σ) (Z) : DeRham F V (fun g => c g - (V g * Z - Z * V g)) σ := fun k =>
  (d k).imp' (· - Z.map (algebraMap C _)) fun Y e w i j => (e w i j).trans (Eq.dvd (by
    simp only [Matrix.sub_apply, Matrix.map_apply, smul_sub, smul_algebraMap, Matrix.mul_apply, mul_comm (Z _ _), Finset.sum_sub_distrib]
    simp only [map_sub, map_sum, map_mul, Algebra.smul_def]; ring))

theorem RowLifts.sub_cob {i} (r : RowLifts V c i) (Z) : RowLifts V (fun g => c g - (V g * Z - Z * V g)) i := by
  obtain ⟨k, y, z, ne, e⟩ := r
  refine ⟨k, y, fun j => z j - ∑ a, Z a j • y a, ne, fun w j => ⟨(e w j).1, ?_⟩⟩
  have m (A B : Matrix ν ν C) : ∑ a, (A * B) a j • y a = ∑ b, B b j • ∑ a, A a b • y a := by
    have := congrFun (matVec_mul Bᵀ Aᵀ y) j
    rwa [← Matrix.transpose_mul] at this
  have : V (weilToGalois w) i i • w.1 • ∑ a, Z a j • y a = nrm C w ^ k • ∑ b, Z b j • ∑ a, V (weilToGalois w) a b • y a := by
    rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [smul_comm w.1, smul_comm _ (Z a j), (e w a).1, smul_comm]
  simp only [smul_sub, this, (e w j).2, Matrix.sub_apply, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, m, smul_add]; abel

include hp

theorem IsTan.deRham (T : IsTan V c) (o : IsOrd V h) {i₀ l : ν} (ext : ∀ j, h l ≤ h j ∧ h j ≤ h i₀) (v : V2 V l (h i₀ - h l))
    (tr : ∀ g, (c g * V g⁻¹).trace = 0) (row : ∀ i ≠ l, RowLifts V c i) (σ) : DeRham F V c σ := by
  have this (i) : ∃ (k : ℕ) (y z : ν → Per p C), (∀ j, h i < h j → y j = 0) ∧ (y i ∣ Sen.lk C F fun _ => k) ∧ (i = l → y = Pi.single l 1) ∧
      (i ≠ l → y ∈ rows V i k ∧ ∀ w j, V (weilToGalois w) i i • w.1 • z j = nrm C w ^ k • ∑ a, (V (weilToGalois w) a j • z a + c (weilToGalois w) a j • y a)) := by
    obtain rfl | n := eq_or_ne i l
    · exact ⟨0, Pi.single i 1, 0, fun j t => by simp [ne_of_apply_ne h t.ne], by simp⟩
    obtain ⟨k, y, z, ne, e⟩ := row i n
    have m : y ∈ rows V i k := fun w j => (e w j).1
    obtain ⟨a, a0, ha⟩ := row_lead F o hp m
    exact ⟨k, y, z, row_tri o hp m, (GoodPositionUniqueness.dvd_smul (.mk0 a (a0 ne))).1 ha.dvd, (absurd · n), fun _ => ⟨m, fun w j => (e w j).2⟩⟩
  choose k y z tri dv yl hy hz using this
  obtain ⟨x, hx, v⟩ := v
  have x0 (i) (n : i ≠ l) : ∑ a, y i a * x a = 0 := no_period o hp n (k i + (h i₀ - h l)) fun w => by
    rw [zpow_add₀ (nrm_ne w), zpow_natCast, mul_smul, smul_smul _ (V _ l l), mul_comm]
    trans ∑ a, (V (weilToGalois w) i i • w.1 • y i a) * w.1 • x a
    · simp only [Finset.smul_sum, smul_mul', smul_mul_assoc]
    simp only [hy i n w _, Finset.smul_sum (r := (_ * _ : C)), ← mul_smul_comm (_ * _ : C), ← hx]
    simp only [smul_mul_assoc, Finset.sum_mul, Finset.mul_sum, mul_smul_comm (_ : C)]
    rw [Finset.sum_comm, Finset.smul_sum]
  intro m
  obtain ⟨n, hn⟩ : ∃ n, ∑ i, k i = n := ⟨_, rfl⟩
  obtain ⟨P, Q, D⟩ := exists_diag F o hp (m + 1 + n * 4) σ
  obtain ⟨q⟩ := nonempty_quo C F (m + 1 + n * 4) σ hp
  refine ((D.mono (by omega)).cob_iff o hp).2 fun a b => ?_
  rw [← inv_mul_cancel_right (ch o a) (emb C σ ^ (n * 4))]
  refine (GoodPositionUniqueness.Triv.cancel F hp (q.triv.2 ?_)).imp fun _ e w => (pow_dvd_pow _ m.le_succ).trans (e w)
  have key := (q.diag D).main (c := fun w => (c (weilToGalois w)).map q.ι) (Y := .of fun i j => q.π (y i j)) (Z := .of fun i j => q.π (z i j))
    (η := fun w i => q.ι ((nrm C w ^ k i)⁻¹ * V (weilToGalois w) i i)) (x := q.π ∘ x) (i₀ := i₀) (l := l) (s := q.π (F.ell C σ) ^ n)
    (N := fun w => q.ι ((emb C σ)⁻¹ (recip w)) ^ n)
    (fun i n w j => by
      rw [Matrix.of_apply, ← q.act, ← q.π_smul, mul_smul, hy i n w j, inv_smul_smul₀ (pow_ne_zero _ (nrm_ne w))]
      simp [q.π_smul, Matrix.mul_apply, mul_comm])
    (fun i n w j => by
      rw [Matrix.of_apply, ← q.act, ← q.π_smul, mul_smul, hz i n w j, inv_smul_smul₀ (pow_ne_zero _ (nrm_ne w))]
      simp [q.π_smul, Matrix.mul_apply, mul_comm, Finset.sum_add_distrib])
    (fun i n => by simpa [Matrix.mulVec, dotProduct] using congrArg q.π (x0 i n))
    (by rw [← RingHom.map_mulVec]; exact q.unit (D.coprime o hp (by omega) hx (v (F.pt σ))))
    (by ext; simp [yl l rfl, Pi.single_apply])
    (by
      rw [GoodPositionUniqueness.Low.det (inj o) fun i j t => by simp [tri i j (by omega)]]
      exact (Finset.prod_dvd_prod_of_dvd _ _ fun i _ => (map_dvd q.π (dv i)).trans (q.lk_dvd_ell_pow hp _)).trans (by rw [Finset.prod_pow_eq_pow_sum, hn]))
    (fun w => by rw [smul_pow', ← mul_pow, ← q.act, ← q.π_smul, (Sen.eig_ell C F σ hp).1, smul_smul, ← BlockBundleRank.mul_val, inv_mul_cancel]; simp)
    (fun w i => (diag_ne o _ i).isUnit.map _)
    (fun w => ⟨(V (weilToGalois w)⁻¹).map q.ι, by rw [← Matrix.map_mul, ← map_mul]; simp, by rw [← Matrix.map_mul, ← AddMonoidHom.map_trace, tr, map_zero]⟩)
    (fun b n => by simpa only [q.triv, diagonalCharacter_apply, q.proj_transformedCocycle] using D.pos o hp T.cont T.mul ((ext b).2.lt_of_ne ((inj o).ne n))) a b
  simpa only [BlockBundleRank.mul_val, ← inv_pow, ContinuousMonoidHom.pow_apply, Units.val_pow_eq_pow_val, diagonalCharacter_apply, map_mul, map_pow, q.proj_transformedCocycle, ← pow_mul] using key

theorem IsTan.ordinary (T : IsTan V c) (o : IsOrd V h) {l : ν} (dr : ∀ σ, DeRham F V c σ)
    (tr : ∀ g, (c g * V g⁻¹).trace = 0) (row : ∀ i ≠ l, RowLifts V c i) :
    ∃ Z : Matrix ν ν C, ∀ g i j, h i ≤ h j → c g i j = (V g * Z - Z * V g) i j := by
  obtain ⟨d₀, bd⟩ := Finite.exists_ge fun x : ν × ν => h x.1 - h x.2
  have key (d) (le : d₀ ≤ d) : d ≤ 0 → ∃ Z, ∀ g, GoodPositionUniqueness.Low h d (c g - (V g * Z - Z * V g)) := by
    induction d, le using Int.le_induction with
    | base => exact fun _ => ⟨0, fun g i j t => by have := bd (i, j); dsimp only at this; omega⟩
    | succ d _ ih =>
      intro neg
      obtain ⟨Z, t⟩ := ih (by omega)
      have T := T.sub_cob o.cont Z
      have this (i j) : ∃ a, (h i < h j + d → a = 0) ∧ (h i ≤ h j + d → ∀ g, (c g - (V g * Z - Z * V g)) i j = V g i i * a - a * V g j j) := by
        obtain n | e := ne_or_eq (h i) (h j + d)
        · exact ⟨0, fun _ => rfl, fun le g => by rw [t g i j (le.lt_of_ne n)]; simp⟩
        refine (neg_split F o hp (by omega) (T.cont.matrix_elem i j) (T.entry o t e.le) fun σ k => ?_).imp fun a k => ⟨(absurd e ·.ne), fun _ => k⟩
        obtain ⟨P, Q, D⟩ := exists_diag F o hp k σ
        convert (D.cob_iff (c := fun g => c g - (V g * Z - Z * V g)) o hp).1 ((dr σ).sub_cob F Z k) i j using 2
        exact (D.tc_eq_algebraMap_of_low (c := fun g => c g - (V g * Z - Z * V g)) o (t _) e.le).symm
      choose A a e using this
      refine ⟨Z + .of A, fun g i j lt => ?_⟩
      have le : h i ≤ h j + d := by omega
      have := e i j le g
      simp only [mul_add, add_mul, Matrix.sub_apply, Matrix.add_apply, (low o g).left (A := .of A) (inj o) a le,
        (low o g).right (A := .of A) (inj o) a le, Matrix.of_apply] at this ⊢
      linear_combination this
  obtain ⟨Z, t⟩ := key 0 (by simpa using bd (l, l)) le_rfl
  suffices ∀ c, IsTan V c → (∀ g, GoodPositionUniqueness.Low h 0 (c g)) → (∀ i ≠ l, RowLifts V c i) → ∀ g, (c g * V g⁻¹).trace = 0 → ∀ i, c g i i = 0 by
    refine ⟨Z, fun g i j le => sub_eq_zero.1 (le.lt_or_eq.elim (fun _ => t g i j (by omega)) fun e => ?_)⟩
    obtain rfl := inj o e
    refine this _ (T.sub_cob o.cont Z) t (fun i n => (row i n).sub_cob Z) g ?_ i
    rw [sub_mul, sub_mul, Matrix.trace_sub, Matrix.trace_sub, tr, Matrix.trace_mul_cycle, mul_assoc Z, ← map_mul, ← map_mul]; simp
  intro c T t row g tr
  have zero (i) (n : i ≠ l) : c g i i = 0 := by
    obtain ⟨k, y, z, ne, e⟩ := row i n
    have m : y ∈ rows V i k := fun w j => (e w j).1
    have y0 := row_tri o hp m
    obtain ⟨a, a0, ha⟩ := row_lead F o hp m
    have E (w j) (le : h i ≤ h j) := (e w j).2.trans (c := nrm C w ^ k • (∑ a, V (weilToGalois w) a j • z a + c (weilToGalois w) j j • y j))
      (by rw [Finset.sum_add_distrib, sum_lead o (t _) fun a l => y0 a (le.trans_lt l)])
    have z0 (j) (l : h i < h j) : z j = 0 := row_zero (i := i) (k := k) o hp
      (fun w b _ => by rw [E w b (by omega), y0 b (by omega), smul_zero, add_zero]) (absurd · l.not_ge)
    replace E := (E · i le_rfl)
    simp only [sum_lead o (low o _) z0, ha] at E
    have := Sen.char0 p C
    obtain ⟨u, hu⟩ := Sen.ellMonomial_dvd_of_dvd_coboundary (k := fun _ => k) (δ := ch o i / (Sen.xz C (fun _ => k) * ch o i)) (x := z i) F hp
      (fun σ n l => by
        rw [div_mul_cancel_right, ← Sen.xz_neg, Sen.wt_xz]; exact (Ne.isUnit (by simpa [neg_add_eq_zero] using l.ne')).isRegular)
      fun w => (GoodPositionUniqueness.dvd_smul _).1 ⟨algebraMap C _ (nrm C w ^ k * c (weilToGalois w) i i * a), (smul_twistedCoboundary_div w).trans (by
        rw [BlockBundleRank.mul_val, diagonalCharacter_apply, xz_nrm, zpow_natCast, E]; simp only [Algebra.smul_def, map_mul]; ring)⟩
    obtain ⟨b, mb, eb, k0⟩ := gal_cls o (T.cont.matrix_elem i i) (T.entry o t (by simp))
    obtain ⟨s, hs⟩ := k0 ((Sen.cls_zero_iff mb).2 ⟨a⁻¹ • u, fun w => by
      have : V (weilToGalois w) i i • w.1 • u = V (weilToGalois w) i i • u + a • algebraMap C _ (c (weilToGalois w) i i) := by
        refine (Sen.eigen_ellMonomial C F (fun _ => k) hp).2.injective (smul_right_injective _ (pow_ne_zero k (nrm_ne (C := C) w)) ?_)
        have := E w
        simp only [hu, smul_mul', weil_smul_periodPower F hp, Algebra.smul_def] at this ⊢
        linear_combination this
      rw [eb, Units.val_inv_eq_inv_val, eq_inv_smul_iff₀ (Units.ne_zero _), map_smul, smul_comm, smul_twistedCoboundary_div, diagonalCharacter_apply, this, add_sub_cancel_left,
        inv_smul_smul₀ (a0 ne)]⟩)
    rw [hs]; ring
  intro i
  obtain n | rfl := ne_or_eq i l
  · exact zero i n
  simp only [Matrix.trace, Matrix.diag_apply, fun i => (low o g⁻¹).right (i := i) (j := i) (inj o) (t g) (by simp)] at tr
  rw [Fintype.sum_eq_single i fun j n => by rw [zero j n, zero_mul]] at tr
  exact (mul_eq_zero.1 tr).resolve_right (diag_ne o _ _)

theorem IsTrue.unique [Module.Finite C S] [IsLocalRing S] {N : ℕ} {D D' : Def K C S (Fin (N + 1))} {h} (o : IsOrd D.V h)
    (anti : Antitone h) (v : V2 D.V (Fin.last N) (h 0 - h (Fin.last N))) {δ χ} (a : IsTrue C D.U δ χ) (b : IsTrue C D'.U δ χ)
    (res : ∀ i g, D.r (δ i g) = D.V g i i) {ϑ : S} (ne : ϑ ≠ 0) (r0 : D.r ϑ = 0) (soc : ∀ s, s * ϑ = D.r s • ϑ)
    {c : K.fixingSubgroup → Matrix (Fin (N + 1)) (Fin (N + 1)) C} (e : ∀ g i j, D'.U g i j = D.U g i j + c g i j • ϑ) :
    ∃ Z : Matrix (Fin (N + 1)) (Fin (N + 1)) C, ∀ g i j, j ≤ i → c g i j = (D.V g * Z - Z * D.V g) i j := by
  obtain ⟨F⟩ := nonempty_frame K hp
  have hV (g i j) : D.r (D.U g i j) = D.V g i j := rfl
  have soc' (s) : ϑ * s = D.r s • ϑ := (mul_comm ..).trans (soc s)
  have T : IsTan D.V c := by
    obtain ⟨μ, one⟩ := Module.Projective.exists_dual_eq_one C ne
    refine ⟨continuous_matrix fun i j => ((D'.cts i j μ).sub (D.cts i j μ)).congr (by simp [e, one]), fun g g' => Matrix.ext fun i j => ?_⟩
    have := congr(μ ($(map_mul D'.U g g') i j))
    simp only [Matrix.mul_apply, e] at this
    simp [Matrix.mul_apply, mul_add, add_mul, soc, soc', r0, one, hV, Finset.sum_add_distrib, mul_comm (c g' _ _)] at this ⊢
    linear_combination this
  have tr (g) : (c g * D.V g⁻¹).trace = 0 := by
    have one : D.U g * D.U g⁻¹ = 1 := by rw [← map_mul]; simp
    have : D'.U g * D.U g⁻¹ = 1 + ϑ • (c g * D.V g⁻¹).map (algebraMap C S) := by
      rw [← one]; ext i j
      simp [Matrix.mul_apply, e, add_mul, soc', hV, Finset.sum_add_distrib, Finset.sum_smul, smul_smul]
    replace := congrArg Matrix.det this
    rw [Matrix.det_mul, b.det, ← a.det, ← Matrix.det_mul, one, Matrix.det_one_add_smul, ← AddMonoidHom.map_trace, sq, soc ϑ, r0, soc] at this
    simpa [ne] using this
  have row (i) (n : i ≠ Fin.last N) : RowLifts D.V c i := by
    obtain ⟨k, y, m, y0, z, hz⟩ := GoodPositionUniqueness.exists_lift D.r hp o hV (res i) (a.period i n) (b.period i n) ne r0 soc e
    exact ⟨k, y, z, y0, fun w j => ⟨m w j, hz w j⟩⟩
  exact (T.ordinary F hp o (T.deRham F hp o (fun j => ⟨anti j.le_last, anti j.zero_le⟩) v tr row) tr row).imp fun Z k g i j le => k g i j (anti le)

end ArtinAllFields.EF.LocalAtP
