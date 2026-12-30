import Gln.ArtinConjecture.AllFields.GaloisPoints.Coincidences.SpecialFibre
import Gln.ArtinConjecture.AllFields.GaloisPoints.Derivations.Twists
import Gln.ArtinConjecture.AllFields.GaloisPoints.NonSpanningLocus.DimensionCount
import Gln.ArtinConjecture.AllFields.GaloisPoints.ArrowsWithCharts
import Gln.ArtinConjecture.AllFields.CharacterSpaces.InitialPoints
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.FamilyConstruction
open ArtinSoluble CA Gal IsLocalRing Function Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev} {k : Type} [Field k]

theorem triangular {V X ι : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V] [AddCommGroup X] [Module k X] (φ : ι → V →ₗ[k] X)
    (B : ι → Submodule k X) (fin : ∀ i, FiniteDimensional k (B i)) (w : ι → ℕ) (s : Finset ι)
    (h : ∀ v, ∀ i ∈ s, (∀ j ∈ s, w j < w i → φ j v = 0) → φ i v ∈ B i) :
    ∃ U : Submodule k V, (∀ v ∈ U, ∀ i ∈ s, φ i v = 0) ∧ finrank k V ≤ finrank k U + ∑ i ∈ s, finrank k (B i) := by
  classical
  induction s using Finset.induction_on_max_value w with
  | empty => exact ⟨⊤, by simp⟩
  | insert a s n mx ih =>
    obtain ⟨U, z, le⟩ := ih fun v i m e => h v i (by simp [m]) (by grind)
    refine ⟨(φ a ∘ₗ U.subtype).ker.map U.subtype, ?_, ?_⟩
    · rintro _ ⟨v, m, rfl⟩; exact (Finset.forall_mem_insert ..).2 ⟨m, z v v.2⟩
    have := (φ a ∘ₗ U.subtype).finrank_range_add_finrank_ker
    have := Submodule.finrank_mono (s := (φ a ∘ₗ U.subtype).range) (t := B a) (by
      rintro _ ⟨v, rfl⟩; exact h v a (by simp) (by have := z v v.2; grind))
    rw [Submodule.finrank_map_subtype_eq, Finset.sum_insert n]; omega

theorem kills_torsion [CharP k p] (hS : S.Full) (deep : S.IsDeep) {η} (h : η ∈ S.homs k) (t : ∀ v, Wild v → ∀ g ∈ Tors v, η g = 0) {g}
    (hg : IsOfFinOrder (S.toCl g)) : η g = 0 := by
  let _ := ZMod.algebra k p
  refine (forall_dual_apply_eq_zero_iff (ZMod p) _).1 fun l => ?_
  obtain ⟨ξ, m, e⟩ := BaseChange₃.exists_lift hS (ψ := l ∘ η) ⟨by simp [h.1], fun g m => by simp [h.2 g m]⟩ fun w hw nd g hg fin => by
    obtain ⟨m, e⟩ : ∃ m : F.G, m.1 • w = (F.prime w).place := ⟨⟨_, F.mover_mem w⟩, F.mover_smul w⟩
    have c (x) (hx : x ∈ w.D ⊓ F.G) : m.1 * x * m.1⁻¹ ∈ (F.prime w).D :=
      Subgroup.mem_inf.2 ⟨e ▸ Place.conj_mem_D_smul.2 hx.1, (m * ⟨x, hx.2⟩ * m⁻¹).2⟩
    have mg : ↑g ∈ w.D ⊓ F.G := ⟨hg, g.2⟩
    rw [cl_of_mem mg] at fin
    have := t (F.prime w) (by rw [Wild, ← e]; exact Place.smul_mem_pPlaces.2 ((deep w hw).resolve_right nd)) (m * g * m⁻¹) ⟨(c g mg).1, by
      erw [cl_of_mem (c g mg)]; exact (Cl.conj (S := .univ) (T := .univ) m.1 c fun _ => id).toMonoidHom.isOfFinOrder fin⟩
    obtain ⟨f, hf⟩ := S.mem_homs_iff.1 h
    simp_all
  obtain ⟨f, hf⟩ := S.mem_homs_iff.1 m
  refine (congrFun e g).symm.trans ?_
  simp [BaseChange₃.bar, hf, (f.isOfFinOrder hg).eq_one']

variable (k S) in
theorem exists_detect [CharP k p] : ∃ γ : Fin (finrank ℤ_[p] (S.homs ℤ_[p])) → F.G, ∀ η ∈ S.homs k, (∀ g, IsOfFinOrder (S.toCl g) → η g = 0) →
    (∀ i, η (γ i) = 0) → ∀ g, η g = 0 := by
  obtain ⟨π, su, ker⟩ := Sheet.exists_rank_cl (S := S)
  have sc : Surjective S.toCl := toCl_surjective _ _
  choose γ hγ using fun i => su.comp sc (.ofAdd (Pi.single i 1))
  simp only [comp] at hγ
  refine ⟨γ, fun η m t z g => ?_⟩
  obtain ⟨f, hf⟩ := S.mem_homs_iff.1 m
  choose c hc using fun i => Ideal.mem_span_singleton.1 (PadicInt.appr_spec 1 ((π (S.toCl g)).toAdd i))
  obtain ⟨y, hy⟩ := su (.ofAdd c)
  obtain ⟨x, hx⟩ := sc (S.toCl g / (∏ i, S.toCl (γ i) ^ ((π (S.toCl g)).toAdd i).appr 1) / y ^ p)
  have := t x (ker _ (by
    apply Multiplicative.toAdd.injective; funext i
    simp [hx, hy, hγ, Pi.single_apply, hc]))
  rw [hf, hx] at this
  simp only [map_div, map_prod, map_pow, toAdd_div, toAdd_prod, toAdd_pow, ← hf, z] at this
  simpa using this

variable {z : Point (Y n b S)} (h0 : I0 n b S ≤ z.ker)
include h0

theorem t_zero : z.f ∘ (upt n b S).t = 0 := funext fun j => h0 (GaloisCoincidences.t_mem j)

section
variable {d : Y n b S → z.k} {s} (hd : d ∈ Der z.f s) (dt : ∀ j, d ((upt n b S).t j) = 0)
include hd dt

theorem d_omul_eq_sum (x y i l) : d (triangularAlgebraMul (upt n b S).t x y i l) =
    ∑ m, if i ≤ m ∧ m ≤ l ∨ l ≤ m ∧ m ≤ i then z.f (x i m) * d (y m l) + d (x i m) * z.f (y m l) else 0 := by
  have : GaloisCoincidences.dual hd ∘ (upt n b S).t = 0 := funext fun j => by ext; simpa using h0 (GaloisCoincidences.t_mem j); simp [dt]
  rw [← GaloisCoincidences.snd_dual hd, orderMul_apply, map_sum, TrivSqZeroExt.snd_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, map_mul, map_cst, this, cst_zero]; split_ifs <;> simp

theorem d_omul_eq_two_terms_of_ne {x y : Mat n (Y n b S)} {i l : Fin (n + 1)} (ne : i ≠ l)
    (hx : ∀ m, i ≤ m ∧ m < l ∨ l < m ∧ m ≤ i → d (x i m) = 0) (hy : ∀ m, i < m ∧ m ≤ l ∨ l ≤ m ∧ m < i → d (y m l) = 0) :
    d (triangularAlgebraMul (upt n b S).t x y i l) = z.f (x i i) * d (y i l) + d (x i l) * z.f (y l l) := by
  rw [d_omul_eq_sum h0 hd dt, Fintype.sum_eq_add i l ne, if_pos (by omega), if_pos (by omega), hx i (by omega), hy l (by omega)]; ring
  intro m _; split_ifs; simp [hx m (by omega), hy m (by omega)]; rfl

theorem mem_arrows (sep : ∀ w ∈ S.primes, Deep w → Injective fun i => z.pt.χ i (frob w)) {i l : Fin (n + 1)} (ne : i ≠ l)
    (H : ∀ a c : Fin (n + 1), a.1 - c + (c - a) < i.1 - l + (l - i) → (∀ g, d (((upt n b S).x g).y a c) = 0) ∧ ∀ v, d ((upt n b S).k v a c) = 0) :
    (fun g => z.pt.χ l g⁻¹ * d (((upt n b S).x g).y i l), fun v => -d ((upt n b S).k v i l)) ∈ z.arrows i l := by
  have U := isLocPt_universalPoint n b S
  have Z := GaloisCoincidences.specialFibreEquations_pt h0
  have χ (a g) : z.f (((upt n b S).x g).y a a) = z.pt.χ a g := rfl
  have p0 : (p : z.k) = 0 := by simpa using h0 (Ideal.subset_span (.inl rfl))
  set c := fun g => z.pt.χ l g⁻¹ * d (((upt n b S).x g).y i l) with hc
  have co (g h) : c (g * h) = c g + z.pt.ratio i l g * c h := by
    simp only [hc]
    rw [U.mul, groupMul_y_eq_algebraMul, d_omul_eq_two_terms_of_ne h0 hd dt ne (fun m _ => (H _ _ (by omega)).1 _) (fun m _ => (H _ _ (by omega)).1 _), χ, χ, mul_inv_rev, Z.mul, GPt.ratio]
    linear_combination z.pt.χ l g⁻¹ * d (((upt n b S).x g).y i l) * Z.inv l h
  have un (g) (m : g ∈ inertiaOff F.G S.set) : c g = 0 := by simp [hc, U.unr g m, ne, GaloisCoincidences.d_zero hd]
  refine ⟨co, ?_, un, fun w dp => ?_, fun v ⟨wi, u⟩ g hg => ?_, fun v hv => ?_⟩
  · convert isCont_der (p := p) (A := Y n b S) (R := z.k) (by simp [p0]) hd (((U.cont_y l l).comp continuous_inv).mul (U.cont_y i l)) using 2 with g
    simp [hd.2.1, (H l l (by omega)).1, χ, hc]
  · dsimp only
    by_cases m : w ∈ S.primes
    · have e := congrArg c (Subtype.ext (Place.IsDeep.commute (K := F.K) dp ⟨tau_mem dp.not_wild, (tau w).2⟩ ⟨frob_mem w, (frob w).2⟩) :
        tau w * frob w = frob w * tau w)
      have := (cobd_mem_arrows h0 i l).2.2.2.1 w dp
      rw [co, co] at e; dsimp only at this
      apply mul_left_cancel₀ (sub_ne_zero.2 fun e : z.pt.ratio i l (frob w) = 1 => ne (sep w m dp (Z.ratio_eq.1 e)))
      linear_combination c (frob w) * this - e
    · rw [un _ (NonSpan.tau_off m), Point.pt, GaloisCoincidences.slope_map, GaloisCoincidences.slope_zero (U.η_zero w fun h => m (S.mem_primes.2 h.2))]; simp
  · have e : groupLaw₂ (upt n b S).t ⟨(upt n b S).k v, 0⟩ ((upt n b S).loc v g) = groupLaw₂ (upt n b S).t ((upt n b S).x g) ⟨(upt n b S).k v, 0⟩ := by
      rw [GPt.loc, unipotentConj, ← groupMul_assoc, ← groupMul_assoc, ((U.uni v).uinv _).2.2, one_groupMul]
    have o (m) (h : i ≤ m ∧ m < l ∨ l < m ∧ m ≤ i) : d (((upt n b S).loc v g).y m l) = 0 := by
      rw [U.tri v wi g hg m l (by simp only [Out, u, decide_eq_true_eq]; split_ifs <;> omega), GaloisCoincidences.d_zero hd]
    have dl : d ((upt n b S).δ v l g) = 0 := by
      rw [← GaloisCoincidences.snd_dual hd, ← GPt.δ_map, (GaloisCoincidences.isZ _ fun j => by ext; simpa using h0 (GaloisCoincidences.t_mem j); simp [dt]).δ, GPt.χ_map, GaloisCoincidences.snd_dual]
      exact (H l l (by omega)).1 g
    replace e := congrArg (fun x => d (x.y i l)) e
    simp only [groupMul_y_eq_algebraMul] at e
    rw [d_omul_eq_two_terms_of_ne h0 hd dt ne (fun m _ => (H _ _ (by omega)).2 v) (fun m _ => by by_cases e : m = l; (subst e; exact dl); exact o m (by omega)),
      d_omul_eq_two_terms_of_ne h0 hd dt ne (fun m _ => (H _ _ (by omega)).1 g) (fun m _ => (H _ _ (by omega)).2 v), o i (by omega), (U.uni v).2 l, map_one, χ,
      show z.f (((upt n b S).loc v g).y l l) = _ from (GPt.δ_map ..).symm.trans (Z.δ v l g)] at e
    simp only [hc, GPt.ratio]
    linear_combination d ((upt n b S).k v i l) * Z.inv l g - z.pt.χ l g⁻¹ * e
  · suffices (upt n b S).k v i l = 0 by simp [this, GaloisCoincidences.d_zero hd]
    by_cases w : Wild v
    · refine (U.uni v).1 i l ?_
      cases e : up v <;> simp [Out, e, w] at hv ⊢ <;> omega
    · simp [U.k_tame v w, ne]

variable (dy : ∀ g i l, d (((upt n b S).x g).y i l) = 0)
include dy

theorem d_chart (std : b.ψ = 0) {w} (dp : Deep w) (sep : Injective fun i => z.pt.χ i (frob w)) : (fun a => d ((upt n b S).η w a)) = 0 := by
  refine Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero (f := fun i => z.pt.χ i (frob w) - 1) (sub_left_injective.comp sep) fun i => ?_
  have t : GaloisCoincidences.dual hd ∘ (upt n b S).t = 0 := funext fun j => by ext; simpa using h0 (GaloisCoincidences.t_mem j); simp [dt]
  have pw (y : Mat n (DualNumber z.k)) (a) : opow 0 y a i i = y i i ^ a := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [opow_succ, orderMul_apply, Fintype.sum_eq_single i fun m _ => by rw [cst_zero, if_neg (by omega)]; simp]; simp [ih, pow_succ]
  have e := congrArg (·.map (GaloisCoincidences.dual hd)) ((isLocPt_universalPoint n b S).chart w dp)
  rw [Matrix.map_add _ (map_add _), map_orderPolyShift, t] at e
  simpa [orderPolyShift, Matrix.sum_apply, pw, TrivSqZeroExt.snd_sum, dy, Frame.deg, std, mul_comm, GPt.χ, Point.pt] using congrArg (fun x => (x i i).snd) e.symm

theorem d_centre [CharP z.k p] (dk : ∀ v i l, d ((upt n b S).k v i l) = 0) (j) :
    ∃ η ∈ S.homs z.k, (∀ v, Wild v → ∀ g ∈ Tors v, η g = 0) ∧ ∀ g, η g = 0 ↔ d (((upt n b S).x g).e j) = 0 := by
  have U := isLocPt_universalPoint n b S
  have t0 : z.f ((upt n b S).t j) = 0 := h0 (GaloisCoincidences.t_mem j)
  have t : GaloisCoincidences.dual hd ∘ (upt n b S).t = (algebraMap z.k _).comp z.f ∘ (upt n b S).t := funext fun j => (GaloisCoincidences.dual_eq hd).2 (dt j)
  let C (x : Mat n (Y n b S)) := x.map (GaloisCoincidences.dual hd) = x.map ((algebraMap z.k _).comp z.f)
  have cy (g) : C ((upt n b S).x g).y := Matrix.ext fun _ _ => (GaloisCoincidences.dual_eq hd).2 (dy ..)
  let μ (x : Mat n (Y n b S)) := ∏ i : Fin (n + 1) with j.1 < i.1, z.f (x i i)
  have mul {x y : El n (Y n b S)} (a : C x.y) (c : C y.y) : d ((groupLaw₂ (upt n b S).t x y).e j) = μ x.y * d (y.e j) + d (x.e j) * μ y.y := by
    have e₁ : d (defect (upt n b S).t j x.y y.y) = 0 := (GaloisCoincidences.dual_eq hd).1 (by rw [map_defect, map_defect, t, a, c])
    have e₂ {x} (a : C x) : d (minor (upt n b S).t j x) = 0 := (GaloisCoincidences.dual_eq hd).1 (by rw [map_minor, map_minor, t, a])
    rw [← GaloisCoincidences.snd_dual hd]; simp only [groupLaw₂, map_add, map_sub, map_mul]
    simp [e₁, e₂ a, e₂ c, t0, dt, map_minor _ z.f, t_zero h0, minor_zero, μ]
  have Z := GaloisCoincidences.specialFibreEquations_pt h0
  have μm (g h) : μ ((upt n b S).x (g * h)).y = μ ((upt n b S).x g).y * μ ((upt n b S).x h).y :=
    (Finset.prod_congr rfl fun i _ => Z.mul i g h).trans Finset.prod_mul_distrib
  have μi (g) : μ ((upt n b S).x g⁻¹).y * μ ((upt n b S).x g).y = 1 := by rw [← μm]; simp [U.one, μ]
  refine ⟨fun g => μ ((upt n b S).x g⁻¹).y * d (((upt n b S).x g).e j), GaloisPointDerivations.mem_homs (A := Y n b S) (fun g h => ?_)
    (.mul (.prod _ fun i _ => ((U.cont_y i i).comp continuous_inv).map (Algebra.linearMap _ z.k)) (isCont_der (p := p) (by simp) hd (U.cont_e j)))
    fun g m => by simp [U.unr g m, GaloisCoincidences.d_zero hd], fun v w g m => mul_eq_zero_of_right _ ?_, fun g => mul_eq_zero_iff_left (left_ne_zero_of_mul_eq_one (μi g))⟩
  · rw [mul_inv_rev, μm, U.mul, mul (cy g) (cy h)]
    linear_combination μ ((upt n b S).x h⁻¹).y * d (((upt n b S).x h).e j) * μi g + μ ((upt n b S).x g⁻¹).y * d (((upt n b S).x g).e j) * μi h
  have ck : C ((upt n b S).k v) := Matrix.ext fun _ _ => (GaloisCoincidences.dual_eq hd).2 (dk ..)
  have ci : C (uinv (upt n b S).t ((upt n b S).k v)) := by unfold C; rw [map_unipotentInverse, map_unipotentInverse, t, ck]
  have e := congrArg d (congrFun (U.tors v w g m).2 j)
  rw [GPt.loc, unipotentConj, mul (by unfold C; rw [groupMul_y_eq_algebraMul, map_orderMul, map_orderMul, t, ci, cy]) ck, mul ci (cy g)] at e
  simpa [GaloisCoincidences.d_zero hd, μ, (U.uni v).2, ((U.uni v).uinv _).1.2] using e

end

omit h0 in
theorem count (n : ℕ) : ∑ i : Fin (n + 1), ∑ l : Fin (n + 1), (if i ≠ l then if i.1 + 1 = l.1 ∨ l.1 + 1 = i.1 then 2 else 1 else 0) = n * (n + 3) := by
  have a : ∑ i : Fin (n + 1), ∑ l : Fin (n + 1), (if i.1 + 1 = l.1 then 1 else 0) = n := by
    rw [Fin.sum_univ_castSucc]; simp only [Fin.sum_univ_succ]; simp [Fin.val_inj, fun i : Fin n => i.2.ne']
  have a' := Finset.sum_comm.trans a
  have e (i l : Fin (n + 1)) : (if i ≠ l then if i.1 + 1 = l.1 ∨ l.1 + 1 = i.1 then 2 else 1 else 0) + (if i = l then 1 else 0) =
    1 + (if i.1 + 1 = l.1 then 1 else 0) + (if l.1 + 1 = i.1 then 1 else 0) := by split_ifs <;> omega
  have := Fintype.sum_congr _ _ fun i => Fintype.sum_congr _ _ (e i)
  simp only [Finset.sum_add_distrib, a, a', Fintype.sum_ite_eq, Finset.sum_const, Finset.card_fin, smul_eq_mul] at this
  linarith

theorem tangentDim_fibre (hS : S.Full) (deep : S.IsDeep) (std : b.ψ = 0) (sep : ∀ w ∈ S.primes, Deep w → Injective fun i => z.pt.χ i (frob w))
    (co : ∀ i l, i < l → z.corank i l ≤ if i.1 + 1 = l.1 then 1 else 0) :
    z.tangentDim (ts n b S ∪ {a | ∃ i g, (upt n b S).χ i g = a}) ≤ n * finrank ℤ_[p] (S.homs ℤ_[p]) + n * (n + 3) := by
  set s := ts n b S ∪ {a | ∃ i g, (upt n b S).χ i g = a}
  have pm : (p : Y n b S) ∈ z.ker := h0 (Ideal.subset_span (.inl rfl))
  have : CharP z.k p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by simpa using pm)
  have := finite_Der pm s
  have Z := GaloisCoincidences.specialFibreEquations_pt h0
  have dt (d : Der z.f s) (j) : d.1 ((upt n b S).t j) = 0 := d.2.2.2 _ (.inl ⟨j, rfl⟩)
  let φ (a : Fin (n + 1) × Fin (n + 1)) : Der z.f s →ₗ[z.k] (F.G → z.k) × (F.Prime → z.k) :=
    ⟨⟨fun d => (fun g => z.pt.χ a.2 g⁻¹ * d.1 (((upt n b S).x g).y a.1 a.2), fun v => -d.1 ((upt n b S).k v a.1 a.2)),
      fun _ _ => by ext <;> simp <;> ring⟩, fun _ _ => by ext <;> simp [mul_left_comm]⟩
  have ker (d a c) (e : a ≠ c → φ (a, c) d = 0) : (∀ g, d.1 (((upt n b S).x g).y a c) = 0) ∧ ∀ v, d.1 ((upt n b S).k v a c) = 0 := by
    obtain rfl | ne := eq_or_ne a c
    · exact ⟨fun g => d.2.2.2 _ (.inr ⟨a, g, rfl⟩), fun v => by rw [((isLocPt_universalPoint n b S).uni v).2, GaloisCoincidences.d_one d.2]⟩
    · exact ⟨fun g => (mul_eq_zero_iff_left (Z.ne _ _)).1 (congrArg (·.1 g) (e ne)), fun v => neg_eq_zero.1 (congrArg (·.2 v) (e ne))⟩
  have fin (i l) : FiniteDimensional z.k (z.arrows i l) := by
    have r (g) : z.f ((upt n b S).ratio i l g) = z.pt.ratio i l g := (GaloisCoincidences.ratio_map ..).symm
    have e : z.arrows i l = arrowsOf S ((upt n b S).ratio i l) ((upt n b S).slope b i l) (decide (l < i)) (fun _ g => (upt n b S).ratio i l g - 1) z.f := by
      simp only [arrowsOf, comp_def, map_sub, map_one, r, ← GaloisCoincidences.slope_map]; rfl
    rw [e]
    exact finite_arrowsOf pm (by simp [r, Z.ratio_one]) (by simp [r, Z.ratio_mul, -Subtype.forall]) (GaloisCoincidences.cont_ratio i l) (fun g m => by simp [GaloisCoincidences.ratio_unr m]) _ _ _ le_rfl
  obtain ⟨U, hU, le⟩ := triangular φ (fun a => z.arrows a.1 a.2) (fun _ => fin _ _) (fun a => a.1.1 - a.2 + (a.2 - a.1)) {a | a.1 ≠ a.2} fun d a m H =>
    mem_arrows h0 d.2 (dt d) sep (by simpa using m) fun i l lt => ker d i l fun ne => H (i, l) (by simpa) lt
  refine le.trans (add_le_add ?_ ?_)
  · obtain ⟨γ, hγ⟩ := exists_detect S z.k
    let ψ : U →ₗ[z.k] Fin n × _ → z.k := ⟨⟨fun d a => d.1.1 (((upt n b S).x (γ a.2)).e a.1), fun _ _ => rfl⟩, fun _ _ => rfl⟩
    refine (ψ.finrank_le_finrank_of_injective ((injective_iff_map_eq_zero ψ).2 ?_)).trans (by simp)
    rintro ⟨d, m⟩ e
    have H (i l) := ker d i l fun ne => hU d m _ (by simpa)
    refine Subtype.ext (Subtype.ext ((Y.der_ext (by simp) z.f).le ⟨d.2.1, d.2.2.1, ?_⟩))
    rintro _ ⟨j | ⟨g, i, l⟩ | ⟨g, j⟩ | ⟨v, i, l⟩ | ⟨w, i⟩, rfl⟩
    · exact dt d j
    · exact (H i l).1 g
    · obtain ⟨η, a, t, iff⟩ := d_centre h0 d.2 (dt d) (fun g i l => (H i l).1 g) (fun v i l => (H i l).2 v) j
      exact (iff g).1 (hγ η a (fun _ => kills_torsion hS deep a t) (fun i => (iff _).2 (congrFun e (j, i))) g)
    · exact (H i l).2 v
    · by_cases h : Deep w ∧ w.place ∈ S
      · exact congrFun (d_chart h0 d.2 (dt d) (fun g i l => (H i l).1 g) std h.1 (sep w (S.mem_primes.2 h.2) h.1)) i
      · simp [GPt.coord, (isLocPt_universalPoint n b S).η_zero w h, GaloisCoincidences.d_zero d.2]
  · rw [← count, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => ?_
    have a := co i l; have c := co l i
    rw [corank_symm h0 deep] at c
    unfold Point.corank at a c
    change (if i ≠ l then finrank z.k (z.arrows i l) else 0) ≤ _
    split_ifs at a c ⊢ <;> omega

end ArtinAllFields.EisensteinContinuation₃.FamilyConstruction
