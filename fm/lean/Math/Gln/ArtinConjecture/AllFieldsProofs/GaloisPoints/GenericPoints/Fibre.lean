import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.GenericPoints.Level
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.GenericPoints.Homomorphisms
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.GenericPoints.Construction
import Gln.ArtinConjecture.AllFields.GaloisPoints.Coincidences.TangentDimensionDrop
noncomputable section
namespace ArtinAllFieldsProofs.YSeeds
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module ArtinAllFields ArtinAllFields.Gal Finset

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev} {z : Point (Y n b S)}

theorem graded_bound {k V P : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Fintype P] (H : P → ℕ) (N : ℕ)
    (hN : ∀ q, H q < N) (M : P → Type) [∀ q, AddCommGroup (M q)] [∀ q, Module k (M q)] (π : ∀ q, V →ₗ[k] M q) (W : ∀ q, Submodule k (M q))
    (fW : ∀ q, FiniteDimensional k (W q)) (hW : ∀ v q, (∀ q', H q' < H q → π q' v = 0) → π q v ∈ W q) :
    finrank k V ≤ finrank k (⨅ q, LinearMap.ker (π q) : Submodule k V) + ∑ q, finrank k (W q) := by
  classical
  let U (h : ℕ) : Submodule k V := ⨅ q, ⨅ (_ : H q < h), LinearMap.ker (π q)
  have mem {v : V} {h : ℕ} : v ∈ U h ↔ ∀ q, H q < h → π q v = 0 := by simp [U, Submodule.mem_iInf]
  have key : ∀ h ≤ N, finrank k V ≤ finrank k (U h) + ∑ q with H q < h, finrank k (W q) := by
    intro h
    induction h with
    | zero =>
      intro _
      have : U 0 = ⊤ := by ext; simp [mem]
      rw [this, finrank_top]
      exact Nat.le_add_right _ _
    | succ h ih =>
      intro l
      refine (ih (Nat.le_of_succ_le l)).trans ?_
      let g : U h →ₗ[k] ∀ q : {q // H q = h}, W q.1 :=
        LinearMap.pi fun q => ((π q.1).comp (U h).subtype).codRestrict (W q.1) fun v => hW _ _ fun q' l' => mem.1 v.2 q' (by omega)
      have le : U (h + 1) ≤ U h := fun v m => mem.2 fun q l' => mem.1 m q (by omega)
      have ker : LinearMap.ker g = (U (h + 1)).comap (U h).subtype := by
        ext v
        rw [LinearMap.mem_ker, Submodule.mem_comap, mem]
        constructor
        · intro e q l'
          rcases Nat.lt_succ_iff_lt_or_eq.1 l' with a | a
          · exact mem.1 v.2 q a
          · exact congrArg Subtype.val (congrFun e ⟨q, a⟩)
        · exact fun e => funext fun q => Subtype.ext (e q.1 (by omega))
      have rn := g.finrank_range_add_finrank_ker
      have rl := Submodule.finrank_le (LinearMap.range g)
      rw [ker, (Submodule.comapSubtypeEquivOfLe le).finrank_eq] at rn
      rw [Module.finrank_pi_fintype] at rl
      have sp : ∑ q with H q < h + 1, finrank k (W q) = ∑ q with H q < h, finrank k (W q) + ∑ q with H q = h, finrank k (W q) := by
        rw [← Finset.sum_union (Finset.disjoint_filter.2 fun q _ a e => by omega)]
        exact Finset.sum_congr (by ext q; simp; omega) fun _ _ => rfl
      rw [Finset.sum_subtype (F := inferInstance) (Finset.univ.filter fun q => H q = h) (p := fun q => H q = h) (by simp)] at sp
      omega
  have := key N le_rfl
  have e : U N = ⨅ q, LinearMap.ker (π q) := by simp [U, hN]
  rw [e, Finset.filter_true_of_mem fun q _ => hN q] at this
  exact this

section
variable {d : Y n b S → z.k} {s : Set (Y n b S)} (h0 : I0 n b S ≤ z.ker) (hd : d ∈ Der z.f s)
  (dt : ∀ j, d ((upt n b S).t j) = 0) (dχ : ∀ i g, d ((upt n b S).χ i g) = 0)

include h0 in
theorem ft0 : z.f ∘ (upt n b S).t = 0 := funext fun j => h0 (GaloisCoincidences.t_mem j)

include h0 in
theorem inv_mul' (l : Fin (n + 1)) (g : F.G) : z.pt.χ l g * z.pt.χ l g⁻¹ = 1 := (GaloisCoincidences.specialFibreEquations_pt h0).inv l g

include h0 hd dt
theorem entry_mul {i l : Fin (n + 1)} (hy : ∀ g, Below d (ht i l) ((upt n b S).x g).y) (g g' : F.G) :
    d (((upt n b S).x (g * g')).y i l) * z.pt.χ l (g * g')⁻¹ = d (((upt n b S).x g).y i l) * z.pt.χ l g⁻¹ +
      z.pt.ratio i l g * (d (((upt n b S).x g').y i l) * z.pt.χ l g'⁻¹) := by
  rw [(isLocPt_universalPoint n b S).mul, groupMul_y_eq_algebraMul, derivation_omul_least_height hd (ft0 h0) dt (hy g) (hy g') le_rfl, mul_inv_rev, (GaloisCoincidences.specialFibreEquations_pt h0).mul]
  change (_ * z.pt.χ l g' + z.pt.χ i g * _) * _ = _
  simp only [GPt.ratio]
  linear_combination (d (((upt n b S).x g).y i l) * z.pt.χ l g⁻¹) * inv_mul' h0 l g'

theorem entry_pow {i l : Fin (n + 1)} (hy : ∀ g, Below d (ht i l) ((upt n b S).x g).y) (g : F.G) : ∀ m : ℕ,
    d (((upt n b S).x (g ^ m)).y i l) * z.pt.χ l (g ^ m)⁻¹ =
      (∑ c ∈ range m, z.pt.ratio i l g ^ c) * (d (((upt n b S).x g).y i l) * z.pt.χ l g⁻¹)
  | 0 => by simp [(isLocPt_universalPoint n b S).one, Below.one hd (n + 1) i l (Nat.lt_succ_of_le (ht_le i l))]
  | m + 1 => by
    have rp : z.pt.ratio i l (g ^ m) = z.pt.ratio i l g ^ m := by
      induction m with
      | zero => simp [(GaloisCoincidences.specialFibreEquations_pt h0).ratio_one]
      | succ m ih => rw [pow_succ, (GaloisCoincidences.specialFibreEquations_pt h0).ratio_mul, ih, pow_succ]
    rw [pow_succ, entry_mul h0 hd dt hy, entry_pow hy g m, rp, sum_range_succ]; ring

include dχ

theorem chart_const {w : F.Prime} (hw : Deep w) (hs : w ∈ S.primes → z.pt.Sep w) (a : Fin (n + 1)) : d ((upt n b S).η w a) = 0 := by
  classical
  by_cases hS : w ∈ S.primes
  swap
  · rw [(isLocPt_universalPoint n b S).η_zero w fun e => hS (S.mem_primes.2 e.2)]; exact d_zero' hd
  let φ := frob w ^ b.deg w
  have b0 : Below d 0 ((upt n b S).x φ).y := fun _ _ e => absurd e (Nat.not_lt_zero _)
  let c (i : Fin (n + 1)) : z.k := z.pt.χ i φ - 1
  have eq (i : Fin (n + 1)) : ∑ a, d ((upt n b S).η w a) * c i ^ a.1 = 0 := by
    have := dχ i (tau w)
    rw [GPt.χ, (isLocPt_universalPoint n b S).chart w hw, Matrix.add_apply, hd.1, Below.one hd (n + 1) i i (Nat.lt_succ_of_le (ht_le i i)), zero_add,
      orderPolyShift_next hd (ft0 h0) dt b0 (ht_self i).le] at this
    rw [← this]
    refine sum_congr rfl fun a _ => ?_
    rw [opow_diag (ft0 h0), show d (((upt n b S).x φ).y i i) = 0 from dχ i φ]
    simp [c, φ, Matrix.sub_apply]
    exact Or.inl rfl
  have inj : Function.Injective c := by
    intro i l e
    by_contra ne
    have e' : z.pt.χ i φ = z.pt.χ l φ := sub_left_inj.1 e
    have pw (i : Fin (n + 1)) : ∀ m : ℕ, z.pt.χ i (frob w ^ m) = z.pt.χ i (frob w) ^ m := by
      intro m
      induction m with
      | zero => simp [(GaloisCoincidences.specialFibreEquations_pt h0).one]
      | succ m ih => rw [pow_succ, (GaloisCoincidences.specialFibreEquations_pt h0).mul, ih, pow_succ]
    have p0 : (p : z.k) = 0 := by simpa using h0 (p_mem_I0 (n := n) (b := b) (S := S))
    have : CharP z.k p := (CharP.charP_iff_prime_eq_zero Fact.out).2 p0
    simp only [φ, pw, Frame.deg] at e'
    have u := (hs hS ne).ne_zero
    refine u (sub_eq_zero.2 ?_)
    split_ifs at e'
    · exact frobenius_inj z.k p e'
    · simpa using e'
  exact congrFun (Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero (v := fun a => d ((upt n b S).η w a)) inj eq) a

theorem entry_mem {i l : Fin (n + 1)} (ne : i ≠ l) (hs : ∀ w ∈ S.primes, Deep w → z.pt.Sep w)
    (hy : ∀ g, Below d (ht i l) ((upt n b S).x g).y) (hk : ∀ v, Below d (ht i l) ((upt n b S).k v)) :
    (fun g => d (((upt n b S).x g).y i l) * z.pt.χ l g⁻¹, fun v => - d ((upt n b S).k v i l)) ∈ z.arrows i l := by
  have U := isLocPt_universalPoint n b S
  have p0 : (p : z.k) = 0 := by simpa using h0 (p_mem_I0 (n := n) (b := b) (S := S))
  have far : i.1 ≠ l.1 := fun e => ne (Fin.ext e)
  refine ⟨entry_mul h0 hd dt hy, ?_, fun g hg => ?_, fun w hw => ?_, fun v ⟨hv, sd⟩ g hg => ?_, fun v hv => ?_⟩
  · refine IsCont.mul (isCont_der (p := p) (A := Y n b S) (R := z.k) (p0 ▸ .zero) hd (U.cont_y i l)) ?_
    exact ((U.cont_y l l).map (Algebra.linearMap (Y n b S) z.k)).comp continuous_inv
  · simp [U.unr g hg, Below.one hd (n + 1) i l (Nat.lt_succ_of_le (ht_le i l))]
  · let φ := frob w ^ b.deg w
    have e := entry_pow h0 hd dt hy (frob w) (b.deg w)
    show d (((upt n b S).x (tau w)).y i l) * _ = _
    rw [U.chart w hw, Matrix.add_apply, hd.1, Below.one hd (n + 1) i l (Nat.lt_succ_of_le (ht_le i l)), zero_add,
      orderPolyShift_next hd (ft0 h0) dt (hy φ) le_rfl]
    simp only [chart_const h0 hd dt dχ hw (fun a => hs w a hw), zero_mul, zero_add, GPt.slope]
    change _ = (∑ a, z.pt.η w a * ∑ c ∈ range a.1, (z.pt.χ i φ - 1) ^ c * (z.pt.χ l φ - 1) ^ (a.1 - 1 - c)) * z.pt.χ l φ *
      z.pt.χ l (tau w)⁻¹ * (∑ c ∈ range (b.deg w), z.pt.ratio i l (frob w) ^ c) * _
    change (∑ a, z.pt.η w a * (d (((upt n b S).x φ).y i l) * ∑ c ∈ range a.1, (z.pt.χ i φ - 1) ^ c * (z.pt.χ l φ - 1) ^ (a.1 - 1 - c))) * _ = _
    simp only [mul_left_comm (z.pt.η w _) (d _), ← mul_sum]
    linear_combination ((∑ a, z.pt.η w a * ∑ c ∈ range a.1, (z.pt.χ i φ - 1) ^ c * (z.pt.χ l φ - 1) ^ (a.1 - 1 - c)) *
      z.pt.χ l φ * z.pt.χ l (tau w)⁻¹) * e - ((∑ a, z.pt.η w a * ∑ c ∈ range a.1, (z.pt.χ i φ - 1) ^ c * (z.pt.χ l φ - 1) ^ (a.1 - 1 - c)) *
      z.pt.χ l (tau w)⁻¹ * d (((upt n b S).x φ).y i l)) * inv_mul' h0 l φ
  · have o : Out (up v) i l := by
      unfold Out; rw [sd]
      by_cases c : l < i <;> simp [c]
      omega
    have e := conj_next hd (ft0 h0) dt (U.uni v) (hk v) (hy g) (le_refl (ht i l))
    rw [show triangularAlgebraMul (upt n b S).t (triangularAlgebraMul (upt n b S).t (uinv (upt n b S).t ((upt n b S).k v)) ((upt n b S).x g).y) ((upt n b S).k v) i l
      = 0 from U.tri v hv g hg i l o, d_zero' hd] at e
    change 0 = _ + (z.pt.χ i g - z.pt.χ l g) * _ at e
    show _ = (z.pt.ratio i l g - 1) * - _
    simp only [GPt.ratio]
    linear_combination -(z.pt.χ l g⁻¹) * e + d ((upt n b S).k v i l) * inv_mul' h0 l g
  · show - d ((upt n b S).k v i l) = 0
    by_cases w : Wild v
    · have o : Out (!up v) i l := by
        have sd : up v ≠ decide (l < i) := fun e => hv ⟨w, e⟩
        unfold Out
        by_cases c : l < i <;> cases hu : up v <;> simp_all <;> omega
      rw [(U.uni v).1 i l o, d_zero' hd, neg_zero]
    · rw [U.k_tame v w, Below.one hd (n + 1) i l (Nat.lt_succ_of_le (ht_le i l)), neg_zero]

omit dχ in
theorem central_mem (hy : ∀ g a c, d (((upt n b S).x g).y a c) = 0) (hk : ∀ v a c, d ((upt n b S).k v a c) = 0) (j : Fin n) :
    (fun g => d (((upt n b S).x g).e j) * z.f (minor (upt n b S).t j ((upt n b S).x g⁻¹).y)) ∈ kHoms S (Y n b S) z.k := by
  have U := isLocPt_universalPoint n b S
  have p0 : (p : z.k) = 0 := by simpa using h0 (p_mem_I0 (n := n) (b := b) (S := S))
  have t0 := ft0 h0
  let M (g : F.G) := z.f (minor (upt n b S).t j ((upt n b S).x g).y)
  have Mmul (g g') : M (g * g') = M g * M g' := by simp [M, U.mul, minor_mul t0]
  have M1 : M 1 = 1 := by simp [M, U.one]
  have Minv (g) : M g * M g⁻¹ = 1 := by rw [← Mmul, mul_inv_cancel, M1]
  refine ⟨fun g g' => ?_, ?_, fun g hg => ?_, fun v hv g hg => ?_⟩
  · change _ * M (g * g')⁻¹ = _ * M g⁻¹ + _ * M g'⁻¹
    rw [U.mul, deriv_gmul_central hd t0 dt (hy g) (hy g'), mul_inv_rev, Mmul]
    change (M g * _ + _ * M g') * _ = _
    linear_combination (d (((upt n b S).x g').e j) * M g'⁻¹) * Minv g + (d (((upt n b S).x g).e j) * M g⁻¹) * Minv g'
  · refine IsCont.mul (isCont_der (p := p) (A := Y n b S) (R := z.k) (p0 ▸ .zero) hd (U.cont_e j)) ?_
    have : IsCont (Y n b S) M := (IsCont.prod _ fun i _ => (U.cont_y i i).map (Algebra.linearMap (Y n b S) z.k)).congr fun g => by
      have := map_minor (f := z.f) (upt n b S).t j ((upt n b S).x g).y
      rw [t0, minor_zero] at this
      exact this.symm
    exact this.comp continuous_inv
  · simp [U.unr g hg, d_zero' hd]
  · have u0 (a c) : d (uinv (upt n b S).t ((upt n b S).k v) a c) = 0 :=
      (below_unipotentInv_and_deriv hd t0 dt (U.uni v) (n + 1) fun a c _ => hk v a c).1 a c (Nat.lt_succ_of_le (ht_le a c))
    have e := congrArg d (congrFun (U.tors v hv g hg).2 j)
    rw [GPt.loc, unipotentConj, deriv_gmul_central hd t0 dt ?_ (hk v), deriv_gmul_central hd t0 dt u0 (hy g)] at e
    swap
    · exact fun a c => (Below.below_twistedMul hd t0 dt (h := n + 1) (fun a c _ => u0 a c) fun a c _ => hy g a c) a c (Nat.lt_succ_of_le (ht_le a c))
    have one : z.f (minor (upt n b S).t j (uinv (upt n b S).t ((upt n b S).k v))) * z.f (minor (upt n b S).t j ((upt n b S).k v)) = 1 := by
      rw [← minor_mul t0, show triangularAlgebraMul _ _ ((upt n b S).k v) = 1 from congrArg El.y ((U.uni v).uinv (upt n b S).t).2.1, minor_one, map_one]
    simp only [Pi.zero_apply, d_zero' hd, mul_zero, zero_add, zero_mul, add_zero] at e
    show d _ * _ = 0
    linear_combination (z.f (minor (upt n b S).t j ((upt n b S).x g⁻¹).y)) * e -
      (d (((upt n b S).x g).e j) * z.f (minor (upt n b S).t j ((upt n b S).x g⁻¹).y)) * one
end

theorem tangentDim_fibre_le (ok : Ok n b S) (h : z.IsSeed) :
    z.tangentDim (ts n b S ∪ {a | ∃ i g, (upt n b S).χ i g = a}) + (n + 1) * (F.d + tamePrimeCount S.primes + 1) ≤ expectedDimension n S + 2 * n := by
  classical
  have p0 : (p : z.k) = 0 := by simpa using h.le (p_mem_I0 (n := n) (b := b) (S := S))
  obtain ⟨fH, leH⟩ := finrank_kHoms (A := Y n b S) (k := z.k) p0 ok.full ok.deep
  let T : Set (Y n b S) := ts n b S ∪ {a | ∃ i g, (upt n b S).χ i g = a}
  let V := Der z.f T
  have : FiniteDimensional z.k V := finite_Der (h.le p_mem_I0) T
  have dt (d : V) (j) : d.1 ((upt n b S).t j) = 0 := d.2.2.2 _ (.inl ⟨j, rfl⟩)
  have dχ (d : V) (i g) : d.1 ((upt n b S).χ i g) = 0 := d.2.2.2 _ (.inr ⟨i, g, rfl⟩)
  let π (q : Fin (n + 1) × Fin (n + 1)) : V →ₗ[z.k] (F.G → z.k) × (F.Prime → z.k) :=
    { toFun := fun d => (fun g => d.1 (((upt n b S).x g).y q.1 q.2) * z.pt.χ q.2 g⁻¹, fun v => - d.1 ((upt n b S).k v q.1 q.2))
      map_add' := fun d d' => by ext <;> simp <;> ring
      map_smul' := fun r d => by ext <;> simp <;> ring }
  let W (q : Fin (n + 1) × Fin (n + 1)) : Submodule z.k ((F.G → z.k) × (F.Prime → z.k)) := if q.1 = q.2 then ⊥ else z.arrows q.1 q.2
  have fA (i l) : FiniteDimensional z.k (z.arrows i l) := GaloisCoincidences.finite h.le (GaloisCoincidences.std F i l) i l
  have zero {d : V} {q} (e : π q d = 0) :
      (∀ g, d.1 (((upt n b S).x g).y q.1 q.2) = 0) ∧ ∀ v, d.1 ((upt n b S).k v q.1 q.2) = 0 := by
    refine ⟨fun g => ?_, fun v => neg_eq_zero.1 (congrFun (congrArg Prod.snd e) v)⟩
    have := congrFun (congrArg Prod.fst e) g
    exact (mul_eq_zero.1 this).resolve_right ((GaloisCoincidences.specialFibreEquations_pt h.le).ne q.2 g⁻¹)
  have G := graded_bound (k := z.k) (V := V) (fun q : Fin (n + 1) × Fin (n + 1) => ht q.1 q.2) (n + 1)
    (fun q => Nat.lt_succ_of_le (ht_le _ _)) (fun _ => (F.G → z.k) × (F.Prime → z.k)) π W
    (fun q => by by_cases e : q.1 = q.2
                 · rw [show W q = ⊥ from if_pos e]; infer_instance
                 · rw [show W q = z.arrows q.1 q.2 from if_neg e]; exact fA _ _) fun d q H => ?_
  swap
  · unfold W; split_ifs with e
    · refine (Submodule.mem_bot z.k).2 (Prod.ext (funext fun g => ?_) (funext fun v => ?_))
      · show d.1 _ * _ = 0
        rw [← e, show d.1 (((upt n b S).x g).y q.1 q.1) = 0 from dχ d q.1 g, zero_mul]
      · show - d.1 _ = 0
        rw [← e, ((isLocPt_universalPoint n b S).uni v).2, d_one' d.2, neg_zero]
    · exact entry_mem h.le d.2 (dt d) (dχ d) e (fun w hw hd => sep_deep h hw hd)
        (fun g a c l => (zero (H (a, c) l)).1 g) fun v a c l => (zero (H (a, c) l)).2 v
  let U : Submodule z.k V := ⨅ q, LinearMap.ker (π q)
  have cU {d : V} (m : d ∈ U) := fun a c => zero (q := (a, c)) (LinearMap.mem_ker.1 (Submodule.mem_iInf _ |>.1 m (a, c)))
  let ε : U →ₗ[z.k] Fin n → kHoms S (Y n b S) z.k :=
    { toFun := fun d j => ⟨_, central_mem h.le d.1.2 (dt d.1) (fun g a c => (cU d.2 a c).1 g) (fun v a c => (cU d.2 a c).2 v) j⟩
      map_add' := fun d d' => funext fun j => Subtype.ext (funext fun g => by simp [add_mul])
      map_smul' := fun r d => funext fun j => Subtype.ext (funext fun g => by simp [mul_assoc]) }
  have inj : Function.Injective ε := (injective_iff_map_eq_zero ε).2 fun d e => by
    have de (g j) : d.1.1 (((upt n b S).x g).e j) = 0 := by
      refine (mul_eq_zero.1 (congrFun (congrArg Subtype.val (congrFun e j)) g)).resolve_right ?_
      refine right_ne_zero_of_mul_eq_one (a := z.f (minor (upt n b S).t j ((upt n b S).x g).y)) ?_
      rw [← minor_mul (ft0 h.le), ← groupMul_y_eq_algebraMul, ← (isLocPt_universalPoint n b S).mul, mul_inv_cancel, (isLocPt_universalPoint n b S).one, El.one_y, minor_one, map_one]
    refine Subtype.ext (Subtype.ext ?_)
    have : d.1.1 ∈ Der z.f (Set.range (upt n b S).coord) := by
      refine ⟨d.1.2.1, d.1.2.2.1, Set.forall_mem_range.2 fun c => ?_⟩
      cases c with
      | t j => exact dt d.1 j
      | y g i k => exact (cU d.2 i k).1 g
      | e g j => exact de g j
      | k v i k => exact (cU d.2 i k).2 v
      | η w a =>
        by_cases hw : Deep w
        · exact chart_const h.le d.1.2 (dt d.1) (dχ d.1) hw (fun m => sep_deep h m hw) a
        · show d.1.1 ((upt n b S).η w a) = 0
          rw [(isLocPt_universalPoint n b S).η_zero w fun e => hw e.1]; exact d_zero' d.1.2
    rw [Y.der_ext (p0 ▸ .zero)] at this
    exact (Submodule.mem_bot z.k).1 this
  have hU : finrank z.k U ≤ n * (F.d + tamePrimeCount S.primes + 1) := by
    refine (LinearMap.finrank_le_finrank_of_injective inj).trans ?_
    rw [finrank_pi_fintype]
    simpa using Nat.mul_le_mul_left n leH
  have hWq (q : Fin (n + 1) × Fin (n + 1)) : finrank z.k (W q) ≤
      (if q.1 = q.2 then 0 else 1) + ((if q.1 < q.2 then z.corank q.1 q.2 else 0) + if q.2 < q.1 then z.corank q.2 q.1 else 0) := by
    unfold W
    rcases lt_trichotomy q.1 q.2 with o | o | o
    · rw [if_neg o.ne, if_neg o.ne, if_pos o, if_neg (not_lt.2 o.le)]; simp only [Point.corank]; omega
    · rw [if_pos o]; simp
    · rw [if_neg o.ne', if_neg o.ne', if_neg (not_lt.2 o.le), if_pos o, ← corank_symm h.le ok.deep q.1 q.2]; simp only [Point.corank]; omega
  have tot : ∑ q : Fin (n + 1) × Fin (n + 1), finrank z.k (W q) ≤ (n + 1) * n + (n + n) := by
    refine (sum_le_sum fun q _ => hWq q).trans (le_of_eq ?_)
    have cor : ∑ l : Fin (n + 1), ∑ i : Fin (n + 1), (if i < l then z.corank i l else 0) = n := by
      refine Eq.trans ?_ (coranks_eq ok h)
      rw [Point.coranks]
      exact sum_congr rfl fun l _ => by rw [← sum_filter]; exact sum_congr (by ext; simp) fun _ _ => rfl
    rw [sum_add_distrib, sum_add_distrib]
    congr 1
    · simp only [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one]
      rw [show (Finset.univ.filter fun x : Fin (n + 1) × Fin (n + 1) => ¬x.1 = x.2) = (Finset.univ : Finset (Fin (n + 1))).offDiag by ext; simp,
        Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, ← Nat.mul_sub_one, Nat.add_sub_cancel]
    congr 1
    · rw [Fintype.sum_prod_type_right]; exact cor
    · rw [Fintype.sum_prod_type]; exact cor
  unfold expectedDimension
  change finrank z.k V + _ ≤ _
  change finrank z.k V ≤ finrank z.k U + _ at G
  generalize finrank z.k V = a at G
  generalize finrank z.k U = c at G hU
  generalize ∑ q, finrank z.k (W q) = s at G tot
  generalize F.d = D, tamePrimeCount S.primes = N at *
  nlinarith

end ArtinAllFieldsProofs.YSeeds
