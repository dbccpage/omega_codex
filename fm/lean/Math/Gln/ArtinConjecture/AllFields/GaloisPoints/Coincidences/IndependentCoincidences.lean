import Gln.ArtinConjecture.AllFields.GaloisPoints.Coincidences.TangentDimensionDrop
import Gln.ArtinConjecture.AllFields.GaloisPoints.NormalityAndFlatness
noncomputable section
namespace ArtinAllFields.Gal.GaloisCoincidences
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S T : F.Lev} {J : Finset F.Prime} {v : F.Prime}
  {i l : Fin (n + 1)} {z : Point (Y n b S)}

variable (i l) in
def adj : ℕ := if i.1 + 1 = l.1 ∨ l.1 + 1 = i.1 then 1 else 0
theorem adj_comm (i l : Fin (n + 1)) : adj i l = adj l i := if_congr or_comm rfl rfl
theorem corank_eq (z : Point (Y n b S)) (i l) : z.corank i l = rk (std F i l) i l z - 1 := rfl

theorem finrank_own_le_one_add_adj (z : Point (Y n b S)) (i l) : FiniteDimensional z.k (z.own i l) ∧ finrank z.k (z.own i l) ≤ 1 + adj i l := by
  classical
  obtain ⟨s, e, c⟩ : ∃ s : Finset (F.G → z.k), z.own i l = .span z.k s ∧ s.card ≤ 1 + adj i l := by
    unfold adj Point.own
    split_ifs with h
    · exact ⟨{fun g => z.pt.ratio i l g - 1, z.pt.entry i l}, by congr 1; ext; simp [h], Finset.card_le_two⟩
    · exact ⟨{fun g => z.pt.ratio i l g - 1}, by simp [h], by simp⟩
  rw [e]; exact ⟨inferInstance, (finrank_span_finset_le_card s).trans c⟩

theorem exists_indep (h0 : I0 n b S ≤ z.ker) (L : Lin F n) (C : Finset F.Prime)
    (hC : ∀ v ∉ C, Wild v → up v = decide (l < i) → ∃ g ∈ Dec v, L.u z.pt v g ≠ 0) {m : ℕ} (hm : m ≤ rk L i l z - 1 - adj i l - C.card) :
    ∃ β : Fin m → z.arrowsWith i l (L.u z.pt), ∀ a : Fin m → z.k, (fun g => ∑ s, a s * (β s).1.1 g) ∈ z.own i l → ∀ s, a s = 0 := by
  have := finite h0 L i l
  obtain ⟨_, ho⟩ := finrank_own_le_one_add_adj z i l
  let f := (z.own i l).mkQ ∘ₗ .fst _ _ _ ∘ₗ (z.arrowsWith i l (L.u z.pt)).subtype
  let j : LinearMap.ker f →ₗ[z.k] z.own i l × (C → z.k) :=
    ⟨⟨fun x => (⟨x.1.1.1, (Submodule.Quotient.mk_eq_zero _).1 x.2⟩, fun v => x.1.1.2 v), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have h1 := j.finrank_le_finrank_of_injective fun x y e => by
    have e1 : x.1.1.1 = y.1.1.1 := congrArg (·.1.1) e
    refine Subtype.ext (Subtype.ext (Prod.ext e1 (funext fun v => ?_)))
    by_cases c : v ∈ C; · exact congrArg (·.2 ⟨v, c⟩) e
    by_cases w : Wild v ∧ up v = decide (l < i)
    · obtain ⟨g, hg, ne⟩ := hC v c w.1 w.2
      exact mul_left_cancel₀ ne (by rw [← x.1.2.2.2.2.2.1 v w g hg, ← y.1.2.2.2.2.2.1 v w g hg, e1])
    · rw [x.1.2.2.2.2.2.2 v w, y.1.2.2.2.2.2.2 v w]
  rw [finrank_prod, finrank_fintype_fun_eq_card, Fintype.card_coe] at h1
  have h2 : finrank z.k (LinearMap.range f) + finrank z.k (LinearMap.ker f) = rk L i l z := f.finrank_range_add_finrank_ker
  obtain ⟨x, hx⟩ := exists_linearIndependent_of_le_finrank (show m ≤ finrank z.k (LinearMap.range f) by omega)
  choose β hβ using fun s => (x s).2
  refine ⟨β, fun a ha => Fintype.linearIndependent_iff.1 hx a (Subtype.ext ?_)⟩
  have : f (∑ s, a s • β s) = 0 := (Submodule.Quotient.mk_eq_zero _).2 (by convert ha using 1; ext; simp)
  simpa [hβ] using this

theorem exists_new (h0 : I0 n b S ≤ z.ker) (L : Lin F n) (C : Finset F.Prime)
    (hC : ∀ v ∉ C, Wild v → up v = decide (l < i) → ∃ g ∈ Dec v, L.u z.pt v g ≠ 0) (hm : 1 + adj i l + C.card < rk L i l z) :
    ∃ β ∈ z.arrowsWith i l (L.u z.pt), β.1 ∉ z.own i l :=
  let ⟨β, H⟩ := exists_indep h0 L C hC (m := 1) (by omega)
  ⟨_, (β 0).2, fun m => one_ne_zero (H (fun _ => 1) (by simpa using m) 0)⟩

theorem std_ne (h0 : I0 n b S ≤ z.ker) (h : ∃ g ∈ Dec v, z.pt.δ v i g ≠ z.pt.δ v l g) : ∃ g ∈ Dec v, (std F i l).u z.pt v g ≠ 0 := by
  simpa only [std, ne_eq, sub_eq_zero, (specialFibreEquations_pt h0).ratio_eq, (specialFibreEquations_pt h0).δ] using h

theorem exists_mate (hS : S.IsDeep) (h0 : I0 n b S ≤ z.ker)
    (hd : ∀ v, Wild v → up v = decide (i < l) → ∃ g ∈ Dec v, z.pt.δ v l g ≠ z.pt.δ v i g) (h : adj i l < z.corank i l) :
    ∃ γ, IsMate (std F i l) i l z γ :=
  (exists_new h0 (std F l i) ∅ (fun v _ w u => std_ne h0 (hd v w u))
    (by rw [corank_symm h0 hS, adj_comm, corank_eq] at h; rw [Finset.card_empty]; omega)).imp fun _ H => isMate_std h0 H.1 H.2

abbrev Pos (n : ℕ) : Type := Σ l : Fin (n + 1), Finset.Iio l
theorem sum_pos (f : Fin (n + 1) → Fin (n + 1) → ℕ) : ∑ q : Pos n, f q.2 q.1 = ∑ l, ∑ i ∈ .Iio l, f i l :=
  (Fintype.sum_sigma _).trans (Finset.sum_congr rfl fun l _ => Finset.sum_coe_sort _ (f · l))
theorem sum_adj (n) : ∑ q : Pos n, adj q.2.1 q.1 = n := by
  have (l : Fin n) : ∑ i ∈ .Iio l.succ, adj i l.succ = 1 := by
    rw [Finset.sum_eq_single_of_mem l.castSucc (by simp)]
    · simp [adj]
    · exact fun i m ne => if_neg (by simp [Fin.ext_iff, Fin.lt_def] at m ne ⊢; omega)
  rw [sum_pos adj, Fin.sum_univ_succ]; simp [this]

theorem step (ok : Ok n b S) (h0 : I0 n b S ≤ z.ker) (hs : z.pt.Spans) (hd : ∀ v, Wild v → z.pt.Distinct v) :
    ∀ᶠ T in big F, ∀ (h : S ≤ T) (y : Point (Y n b T)), y.ker ≤ (z.at h).ker → I0 n b T ≤ y.ker → y.coranks = z.coranks →
      ∀ X ⊆ (y.ker : Set (Y n b T)), (∀ d ∈ (upt n b T).fib (z.at h).f S.primes, ∀ x ∈ X, d.1 x = 0) →
      y.dim + z.coranks ≤ (z.at h).tangentDim (X ∪ ts n b T) + n := by
  obtain ⟨m, hm⟩ : ∃ m : Pos n → ℕ, ∀ q, m q = z.corank q.2 q.1 - adj q.2.1 q.1 := ⟨_, fun _ => rfl⟩
  have lt (q : Pos n) : q.2.1 < q.1 := Finset.mem_Iio.1 q.2.2
  have pos (s : Σ q, Fin (m q)) : adj s.1.2.1 s.1.1 < z.corank s.1.2 s.1.1 := Nat.lt_of_sub_pos (hm s.1 ▸ s.2.pos)
  choose β hβ using fun q : Pos n =>
    exists_indep (i := q.2) (l := q.1) h0 (std F q.2.1 q.1) ∅ (fun v _ w _ => std_ne h0 (hd v w (lt q).ne)) (m := m q)
      (by rw [hm, corank_eq, Finset.card_empty, Nat.sub_zero])
  have := core ok h0 hs (r := Σ q, Fin (m q)) (·.1.2) (·.1.1) false (fun s => lt s.1) (fun s => std F s.1.2.1 s.1.1)
    (fun s => β s.1 s.2) (fun s => (β s.1 s.2).2) (fun s a ha => hβ s.1 (fun t => a ⟨s.1, t⟩) (by
      convert ha using 2
      rw [Finset.sum_filter, Fintype.sum_sigma, Fintype.sum_eq_single s.1]
      · simp
      · exact fun q ne => Finset.sum_eq_zero fun _ _ => if_neg fun e => ne (Sigma.subtype_ext e.2 e.1)) s.2)
    fun s => exists_mate ok.deep h0 (fun v w _ => hd v w (lt s.1).ne') (pos s)
  filter_upwards [this, eventually_deep] with T H dp h y le y0 e X hX fib
  rw [Point.coranks, Point.coranks, ← sum_pos y.corank, ← sum_pos z.corank] at e
  have mono (i l) : y.corank i l ≤ z.corank i l := (openOn_corank i l (z.corank i l)).of_le y0 le (corank_at h0 h dp i l).le
  replace e := (Finset.sum_eq_sum_iff_of_le fun (q : Pos n) _ => mono q.2 q.1).1 e
  have h1 := H h y le y0 (fun _ => steady_std (y0.trans le)) (fun s => by
    have a := e s.1 (Finset.mem_univ _); have c := pos s; simp only [corank_eq] at a c; omega) X hX fib
  have h2 : z.coranks ≤ Fintype.card (Σ q, Fin (m q)) + ∑ q : Pos n, adj q.2.1 q.1 := by
    rw [Fintype.card_sigma, ← Finset.sum_add_distrib, Point.coranks, ← sum_pos]
    exact Finset.sum_le_sum fun q _ => by rw [Fintype.card_fin, hm]; exact le_tsub_add
  rw [sum_adj] at h2; omega

theorem coranks_at (h0 : I0 n b S ≤ z.ker) (h : S ≤ T) (d : T.IsDeep) : (z.at h).coranks = z.coranks := by
  simp only [Point.coranks, corank_at h0 h d]

theorem eventually_dim_add_le_of_coranks (h : F.IsBase (n + 1) b.A) {r : ℕ} (hr : r ≤ 10) :
    ∀ᶠ T in big F, ∀ z : Point (Y n b T), I0 n b T ≤ z.ker → n + r ≤ z.coranks → z.dim + r ≤ expectedDimension n T := by
  refine (principleY (n := n) (b := b) (wildLev F) (fun _ z => n + r ≤ z.coranks) (fun _ z => z.coranks) r (fun S => ?_) (fun _ => openOn_coranks)
    (fun S T l d z h0 => by simp [coranks_at h0 l d]) ?_).mono fun T H => H (wildLev_le T)
  · rcases n + r with _ | m
    · exact ⟨⊥, by simp⟩
    · simpa using openOn_coranks (n := n) (b := b) (S := S) m
  filter_upwards [eventually_clean h] with S cl _ z h0 B e
  obtain ⟨f, -, g⟩ := cl.general (h0 p_mem_I0) (by omega)
  filter_upwards [step cl.toOk h0 f.spans fun v w => (g v w).2.1, eventually_deep] with T H d l y le y0 _ e
  have a := H l y le y0 e ∅ (by simp) (by simp)
  have := (f.at l d).tangentDim_le (cl.toOk.mono l d) fun v w => by rw [z.pt_at]; exact (g v w).2.1
  rw [Set.empty_union] at a; omega

theorem openOn_and {R : Type} [CommRing R] {I : Ideal R} {m : Point R → ℕ} {r : ℕ} (h : OpenOn I fun z => m z ≤ r) (K : Ideal R) :
    OpenOn I fun z => ¬ (K ≤ z.ker ∧ r < m z) :=
  let ⟨J, H⟩ := h; ⟨K ⊔ J, fun z a => by have := H z a; simp only [sup_le_iff, ← not_le] at this ⊢; tauto⟩

theorem collision (h : F.IsBase (n + 1) b.A) {w : F.Prime} (hw : Deep w) (ne : i ≠ l) :
    ∀ᶠ T in big F, w ∈ T.primes → ∀ z : Point (Y n b T), I0 n b T ≤ z.ker → z.pt.χ i (frob w) = z.pt.χ l (frob w) →
      n + 1 ≤ z.coranks → z.dim + 2 ≤ expectedDimension n T := by
  let S₀ := (wildLev F).add w.place
  have mem : w ∈ S₀.primes := S₀.mem_primes.2 (.inr (Place.mem_prime_self _ _))
  let x (T : F.Lev) := (upt n b T).χ i (frob w) - (upt n b T).χ l (frob w)
  have hx {T} (z : Point (Y n b T)) : Ideal.span {x T} ≤ z.ker ↔ z.pt.χ i (frob w) = z.pt.χ l (frob w) := by
    simp [x, sub_eq_zero, Point.pt]
  refine (principleY (n := n) (b := b) S₀ (fun T z => Ideal.span {x T} ≤ z.ker ∧ n < z.coranks) (fun _ z => z.coranks) 2
    (fun S => openOn_and (openOn_coranks n) _) (fun _ => openOn_coranks)
    (fun S T l d z h0 => by rw [coranks_at h0 l d, hx, hx, z.pt_at]; exact (⟨·, le_rfl⟩)) ?_).mono
    fun T H m z h0 e c => H (Set.union_subset (wildLev_le T) fun _ ⟨g, hg, e⟩ => e ▸ T.isLevel.1.stable g hg _ (T.mem_primes.1 m))
      z h0 ⟨(hx z).2 e, c⟩
  filter_upwards [eventually_clean h, eventually_codim_free h S₀] with S cl fr l₀ z h0 B e
  obtain ⟨f, -, g⟩ := cl.general (h0 p_mem_I0) (by omega)
  have fr := (fr l₀ z (h0 p_mem_I0)).resolve_right (by omega)
  filter_upwards [step cl.toOk h0 f.spans fun v w => (g v w).2.1, eventually_deep] with T H dp ST y le y0 By e
  have z0 := y0.trans le
  have := H ST y le y0 e {x T} (Ideal.span_le.1 By.1) fun d hd => by
    simp [x, d_sub hd.1, fib_χ z0 hd (.inr (primes_subset.2 l₀ mem)) (frob_mem w)]
  have dist (v) (w : Wild v) : (z.at ST).pt.Distinct v := by rw [z.pt_at]; exact (g v w).2.1
  have := (f.at ST dp).tangentDim_le (cl.toOk.mono ST dp) dist
  suffices (z.at ST).tangentDim ({x T} ∪ ts n b T) < (z.at ST).tangentDim (ts n b T) by have := B.2; omega
  have := finite_Der (z0 p_mem_I0) (ts n b T)
  obtain ⟨d, hd, -, K⟩ := (fr.at ST dp).exists_der (cl.toOk.mono ST dp) dist 0
    (fun _ _ => ⟨by simp, by simp, fun _ _ => .const 0, by simp⟩) (fun _ => Matrix.single i i 1) 0
  obtain ⟨-, m, K⟩ := K w mem hw.not_wild
  have diag (x y : Mat n (z.at ST).k) (a) : triangularAlgebraMul 0 x y a a = x a a * y a a := by
    rw [orderMul_apply, Fintype.sum_eq_single a fun m ne => by rw [cst_zero, if_neg (by omega)]; simp]; simp
  have K (a) : d ((upt n b T).χ a (frob w)) = Matrix.single i i 1 a a := (congrFun₂ K a a).trans (by
    rw [(I0_le_iff.1 z0).2, algebraCommutator, Matrix.add_apply, Matrix.sub_apply, diag, diag]; ring)
  refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (fun d a => ⟨a.1, a.2.1, fun x m => a.2.2 x (.inr m)⟩) fun c => ?_)
  simpa [x, d_sub hd, K, ne] using (c hd).2.2 (x T) (.inl rfl)

end ArtinAllFields.Gal.GaloisCoincidences
