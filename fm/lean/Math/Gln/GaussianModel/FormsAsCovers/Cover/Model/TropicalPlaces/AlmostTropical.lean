import Gln.GaussianModel.FormsAsCovers.Cover.Model.TropicalPlaces.Corner
import Gln.GaussianModel.FormsAsCovers.Cover.Model.TropicalPlaces.Horoball

namespace FormsAsCovers.Graph.Covered
open Grand NumberField Tube Filter
variable {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {P : Type} [CoverPlaces n P] {p : P} {h : linearGL n}

theorem exists_level (s : Stays (seen p h)) (z : 0 < (pair p).chain.zp 2) (l : (pair p).chain.zp 2 < duration (seen p h)) : ∃ k, Stays (seen p k) ∧
    order p k = order p h ∧ term (seen p k) = term (seen p h) ∧ (pair p).chain.zp 2 < duration (seen p k) ∧ ∀ i, left (seen p k) i < (pair p).chain.zp 2 := by
  obtain ⟨m, lt⟩ : ∃ m : ℕ, ∀ i, left (seen p h) i < m * (pair p).chain.zp 2 + (pair p).chain.zp 2 :=
    (eventually_all.2 fun _ => ((tendsto_natCast_atTop_atTop.atTop_mul_const z).atTop_add tendsto_const_nhds).eventually_gt_atTop _).exists
  induction m generalizing h with
  | zero => exact ⟨h, s, rfl, rfl, l, by simpa using lt⟩
  | succ m ih =>
    obtain ⟨k, lin, det, s', e, r, move⟩ := s.exists_move (pair p).fixed h.2 two_ne_zero l {i | left (seen p h) i < (pair p).chain.zp 2}
    simp only [Finset.mem_filter_univ] at move
    obtain rfl : r = (pair p).chain.zp 2 := by
      obtain ⟨⟨i, a⟩, j, b⟩ := s.exists_left (pair p).fixed h.2, s'.exists_left (pair p).fixed lin
      have x := (s'.age_nonneg _).trans_eq (move i)
      have y : 0 ≤ left (seen p h) j := s.age_nonneg _
      rw [move] at b; clear * - a b x y z; grind
    obtain ⟨j, b⟩ := s'.exists_right (pair p).fixed lin
    have y : 0 ≤ right (seen p h) j := s.mirror.age_nonneg _
    have q := congrFun e j
    rw [term, term, b, move] at q
    have nn := mul_nonneg m.cast_nonneg z.le
    simpa only [order, position, det, seen, e] using ih (h := ⟨k, lin⟩) s' (by dsimp only [seen] at *; split at q <;> linarith) fun i => by
      have := lt i; push_cast at this; rw [seen, move]; split <;> linarith

theorem exists_corner (s : Stays (seen p h)) (l : (pair p).chain.zp 2 < duration (seen p h)) (level : ∀ i, left (seen p h) i < (pair p).chain.zp 2) {i}
    (least : ∀ j ≠ i, 2 * (pair p).chain.zp 2 < term (seen p h) j - term (seen p h) i) :
    ∃ k, Stays (seen p k) ∧ order p k = order p h ∧ duration (seen p k) ≤ term (seen p h) i ∧ InCorner (seen p k) i := by
  obtain ⟨k, lin, det, s', e, r, move⟩ := s.exists_move (pair p).fixed h.2 two_ne_zero l {i}ᶜ
  have a (j) : 0 ≤ left (seen p h) j := s.age_nonneg _
  have b : 0 ≤ left (view (pair p).chain k) i := s'.age_nonneg _
  have c : 0 ≤ right (view (pair p).chain k) i := s'.mirror.age_nonneg _
  have x : left (view (pair p).chain k) i = left (seen p h) i - r := by simpa using move i
  have y (j) (ne : j ≠ i) : left (view (pair p).chain k) j = left (seen p h) j + (pair p).chain.zp 2 - r := by simpa [ne] using move j
  replace e (j) : duration (view (pair p).chain k) + left (view (pair p).chain k) j + right (view (pair p).chain k) j = term (seen p h) j := congrFun e j
  refine ⟨⟨k, lin⟩, s', by simp only [order, position, det], ?_, fun j ne => ?_, fun j ne => ?_⟩ <;> dsimp only [seen] at *
  exacts [by linarith [e i], by linarith [y j ne, a j, level i], by linarith [y j ne, a i, level j, e i, e j, least j ne]]

variable [IsGauss (Fld n)]

variable (P) in
theorem almost_tropical (two : 2 ≤ frank n) : ∀ᶠ p in almost P, Tropical (pair p).chain (graph (pair p).det) := by
  have lower := duration_le_order P
  have corner := corner_le two (lower.mono fun _ k h m => k ⟨h, m⟩) ((corner_prime P).mono fun _ k v z h m s i a b => k v z ⟨h, m⟩ s i ⟨a, b⟩)
  have first := chamber_order (P := P) (fun i => entry i i - last) (fun _ : Unit => -last) ⟨pack 1 0 (-1), by simp⟩ (lower.mono fun p le h s z l => by
    obtain ⟨k, s, a, b, -, level⟩ := exists_level s z l
    obtain ⟨j, e⟩ := s.exists_right (pair p).fixed k.2
    have := congrFun b j
    exact ⟨j, by simp only [LinearMap.sub_apply, entry_pack, last_pack, term] at this ⊢; linarith [level j, le k s]⟩) (by simp [graph_nonneg])
  have second (i) := chamber_order (P := P) (fun j : Option {j // j ≠ i} => j.elim last (fun j => entry j.1 j.1) - entry i i)
    (fun a : Option _ => a.elim (last - entry i i) (facet i))
    ⟨pack (if · = i then 1 else 2) (if · = i then 0 else 1) 2, by
      refine ⟨?_, ?_, fun _ _ => by rw [entry_pack]; positivity⟩ <;> norm_num +contextual [Option.forall, facet]⟩
    (corner.mono fun p le h s z l => by
      by_contra! big
      obtain ⟨k, s, a, b, l, level⟩ := exists_level s z l
      obtain ⟨k, s, c, d, e⟩ := exists_corner s l level (i := i) fun j ne => by rw [b]; simpa [term] using big (some ⟨j, ne⟩)
      have : 2 * (pair p).chain.zp 2 < order p h - term (seen p h) i := by simpa [term] using big none
      linarith [le k k.2 s i e.1 e.2, congrFun b i])
    (corner.mono fun p le h s m => have k := (inCorner_iff s _).2 fun a => m (some a); (le h h.2 s i k.1 k.2).not_gt (by simpa [k.zero s] using m none))
  filter_upwards [first, eventually_all.2 second] with p a b h m s
  refine ⟨by simpa [term] using a ⟨h, m⟩ s, fun i l => ?_⟩
  obtain ⟨_ | j, k⟩ := b i ⟨h, m⟩ s
  exacts [(l.not_ge (by simpa [term] using k)).elim, ⟨j, j.2, by simpa [term] using k⟩]

end FormsAsCovers.Graph.Covered
