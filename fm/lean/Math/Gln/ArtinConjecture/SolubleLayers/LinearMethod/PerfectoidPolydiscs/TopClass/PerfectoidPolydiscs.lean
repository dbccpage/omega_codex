import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.TopClass.PerfectoidDiscs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Kunneth.PolydiscTower
noncomputable section
open Filter Topology Set
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S]
  {f : R →ₐ[ℂ_[p]] S} {Z : Set (Pt p R)} {Z' : Set (Pt p S)} {k l : ℤ}
open Top
open PerfectoidKunneth (poly_spec poly_times)
variable {ι X : Type} {t : ι → AddChar (PInvertedNaturals p) S} {s : Set ι} {ρ : ℝ}
namespace Top

theorem bij_comp {T : Type} [CommRing T] [Algebra ℂ_[p] T] {W : Set (Pt p T)} {m F G} (a : deRhamComplex.Bij deRhamComplex F Z k W l) (b : deRhamComplex.Bij deRhamComplex G W l Z' m)
    (sub : ∀ x y, G (x - y) = G x - G y) : deRhamComplex.Bij deRhamComplex (fun x => G (F x)) Z k Z' m :=
  ⟨fun _ c => b.1 _ (a.1 _ c), fun _ c => (b.2 _ (a.1 _ c)).trans (a.2 _ c), fun _ c =>
    let ⟨_, c, e⟩ := b.3 _ c; (a.3 _ c).imp fun _ => .imp_right fun q => by simpa [sub] using e.add ((b.2 _ (isSoft_deRham.closed q)).2 q)⟩

theorem poly_above {V} (h : IsPerfPoly f t s Z' Z) (le : V ⊆ Z) (hV : IsSpace V) : IsPerfPoly f t s (above f Z' V) V :=
  ⟨hV, by rwa [above, image_inter_preimage, h.image, inter_eq_right], fun y m => h.lt y m.1,
    fun K a => by simpa only [above, inter_assoc, ← preimage_inter, inter_eq_right.2 a] using h.compact K (a.trans le),
    fun B a b y u z v => h.dense B a b y u.1 z v.1,
    fun Ω ψ τ m l => (h.full Ω ψ τ m.1 l).imp fun χ q => ⟨⟨q.1, by rw [mem_preimage, Pt.comap_of, q.2.1]; exact m.2⟩, q.2⟩⟩

theorem poly_bij {r : ι → ℝ} (hr : ∀ i, r i ∈ Ioo 0 1) {s : List ι} (nd : s.Nodup) (h : IsPerfPoly f t {i | i ∈ s} Z' Z) (k) :
    deRhamComplex.Bij deRhamComplex (fun φ => AlexanderSpanierDeRhamCochain.map f φ * (s.map fun i => AlexanderSpanierDeRhamCochain.top (r i) (t i 1)).prod) Z k Z' (k + 2 * s.length) ∧
    deRhamComplex.Bij deRhamComplex (AlexanderSpanierDeRhamCochain.map f) Z k {y ∈ Z' | ∀ i ∈ s, y (t i 1) ≤ r i} k := by
  induction s generalizing R k Z' with
  | nil => simpa using (IsPerfPoly.isIso (by simpa using h)).deRham_bijective_of_isIso h.base k
  | cons i s ih =>
    obtain ⟨T, _, _, E, g, u, W, rfl, hu, a, b⟩ := IsPerfPoly.step (i := i) (s := {i | i ∈ s}) (by simp only [List.mem_cons] at h; exact h) nd.notMem
    constructor
    · convert bij_comp (a.isLine.bij_top (hr i) k) (ih nd.of_cons b _).1 (by simp [sub_mul]) using 1
      exacts [by simp [AlexanderSpanierDeRhamCochain.map_map, hu, mul_assoc], by simp; ring]
    convert bij_comp (a.isLine.bij_disc (hr i) k) (ih nd.of_cons (poly_above b inter_subset_left (proper_space (a.isLine.proper _ (hr i)) h.base)) _).2 (map_sub _) using 1
    · simp only [AlexanderSpanierDeRhamCochain.map_map]
    ext y; have this (m) := b.image.le ⟨y, m, rfl⟩
    simp [above, hu]; tauto
end Top

variable [Fintype ι]
theorem IsPerfPoly.bij_top (h : IsPerfPoly f t univ Z' Z) {r : ι → ℝ} (hr : ∀ i, r i ∈ Ioo 0 1) (k) :
    deRhamComplex.Bij deRhamComplex (fun φ => AlexanderSpanierDeRhamCochain.map f φ * AlexanderSpanierDeRhamCochain.prod fun i => AlexanderSpanierDeRhamCochain.top (r i) (t i 1)) Z k Z' (k + 2 * Fintype.card ι) := by
  simpa [AlexanderSpanierDeRhamCochain.prod] using (poly_bij hr Finset.univ.nodup_toList (by simpa using h) k).1

variable (D : Disc p ι X)
open Algebra.TensorProduct (includeLeft includeRight productMap)
namespace Top
theorem half : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num

theorem bij_spec : deRhamComplex.Bij deRhamComplex (fun φ => AlexanderSpanierDeRhamCochain.map (Algebra.ofId _ _) φ * AlexanderSpanierDeRhamCochain.topOf D) {.of (.id ℂ_[p] ℂ_[p])} 0 (spec D) (2 * Fintype.card ι) :=
  zero_add (2 * Fintype.card ι : ℤ) ▸ (poly_spec D).bij_top (fun _ => half) 0

theorem closed_one (x : Pt p R) : deRhamComplex.Closed {x} 0 1 := closed_of (A := univ) one_cocycle (by simp) (by simp)

theorem closed : deRhamComplex.Closed (spec D) (2 * Fintype.card ι) (AlexanderSpanierDeRhamCochain.topOf D) := by simpa using (bij_spec D).1 _ (closed_one _)

theorem not_exact : ¬ deRhamComplex.Exact (spec D) (2 * Fintype.card ι) (AlexanderSpanierDeRhamCochain.topOf D) := fun h => by
  obtain ⟨b, c, n⟩ := (((bij_spec D).2 _ (closed_one _)).1 (by simpa)).2
  obtain rfl : b = 0 := (isSoft_deRham.deg_neg _ (by simp)).le c.1
  obtain ⟨c, -, e⟩ := (AlexanderSpanierCochain₃.loc_nil (AlexanderSpanierDeRhamCochain.small_of_null (r := 0) (n _ rfl))).2
  obtain ⟨u, l⟩ := e.exists; norm_num at l

theorem span {ω} (h : deRhamComplex.Closed (spec D) (2 * Fintype.card ι) ω) : ∃ c : ℂ_[p], deRhamComplex.Exact (spec D) (2 * Fintype.card ι) (ω - c • AlexanderSpanierDeRhamCochain.topOf D) := by
  obtain ⟨φ, c, e⟩ := (bij_spec D).3 ω h
  exact (Pt.exists_const _ c).imp fun c q => by simpa [sub_mul] using e.add (((bij_spec D).2 _ (isSoft_deRham.closed q)).2 q)

theorem ball_const {ω} (l : ρ ∈ Ioo 0 1) (h : deRhamComplex.Closed (ball D ρ) k ω) : ∃ c : ℂ_[p], deRhamComplex.Exact (ball D ρ) k (ω - c • 1) := by
  have b : deRhamComplex.Bij deRhamComplex (AlexanderSpanierDeRhamCochain.map (Algebra.ofId _ _)) {.of (.id ℂ_[p] ℂ_[p])} k (ball D ρ) k := by
    convert (poly_bij (fun _ : ι => l) Finset.univ.nodup_toList (by simpa using poly_spec D) k).2 using 1
    ext; simp [mem_ball_iff D l, PerfectoidKunneth.coord]
  obtain ⟨φ, c, e⟩ := b.3 ω h
  exact (Pt.exists_const _ c).imp fun c q => by simpa using e.add ((b.2 _ (isSoft_deRham.closed q)).2 q)

theorem exact_ball {A ω} (h : ExactIn (spec D) A k ω) (l : ρ ∈ Ioo 0 1) (le : ∀ x ∈ A, ∀ i, x (Hol.coord D i 1) ≤ ρ) : deRhamComplex.Exact (spec D) k ω :=
  (h.mono (B := ball D ρ) fun x m => BerkovichPoints.mem_ball l m.1 (le x m.2)).exact (by
    rw [inter_eq_right.2 fun _ m => BerkovichPoints.mem_spec.2 ⟨ρ, l, m⟩]; exact isCompact_ball D l.2)

theorem of_factors {φ : ι → AlexanderSpanierDeRhamCochain p (Hol D)} {c : ι → ℂ_[p]}
    (h : ∀ i, ∃ ρ < 1, ExactIn (spec D) {x | x (Hol.coord D i 1) ≤ ρ} 2 (φ i - c i • AlexanderSpanierDeRhamCochain.top (1 / 2) (Hol.coord D i 1))) :
    deRhamComplex.Exact (spec D) (2 * Fintype.card ι) (AlexanderSpanierDeRhamCochain.prod φ - (∏ i, c i) • AlexanderSpanierDeRhamCochain.topOf D) := by
  choose r l h using h
  obtain ⟨ρ, lt, a, b⟩ := ((eventually_ge_nhds half.2).and (eventually_all.2 fun i => eventually_ge_nhds (l i))).exists_lt
  rw [AlexanderSpanierDeRhamCochain.topOf, ← prod_smul]
  exact exact_ball D (.prod (A := fun i => {x | x (Hol.coord D i 1) ≤ ρ}) (fun i => (h i).mono fun _ m => le_trans m.2 (b i))
    (fun i => by simpa only [AlexanderSpanierDeRhamCochain.step_const_mul, zero_add] using (AlexanderSpanierDeRhamCochain.const_cocycle (c i)).mul (AlexanderSpanierDeRhamCochain.top_cocycle half.1 _))
    fun i x m => AlexanderSpanierDeRhamCochain.null_smul (top_null fun e => m.2 (e.trans_le a)) _) ⟨half.1.trans_le a, lt⟩ (by simp)

theorem radius {r : ι → ℝ} (hr : ∀ i, r i ∈ Ioo 0 1) :
    deRhamComplex.Exact (spec D) (2 * Fintype.card ι) (AlexanderSpanierDeRhamCochain.prod (fun i => AlexanderSpanierDeRhamCochain.top (r i) (Hol.coord D i 1)) - AlexanderSpanierDeRhamCochain.topOf D) := by
  simpa using of_factors D (c := fun _ => 1) fun i => ⟨_, max_lt (hr i).2 half.2, by rw [one_smul]; exact (top_radius _ (hr i).1 half.1).mono fun _ m => m.2.2⟩
end Top

theorem bij_top (hZ : IsSpace Z) {g : Hol D →ₐ[ℂ_[p]] S} (h : IsIso (productMap f g) Z' (times Z (spec D))) (k : ℤ) :
    deRhamComplex.Bij deRhamComplex (fun φ => AlexanderSpanierDeRhamCochain.map f φ * AlexanderSpanierDeRhamCochain.map g (AlexanderSpanierDeRhamCochain.topOf D)) Z k Z' (k + 2 * Fintype.card ι) := by
  simpa [AlexanderSpanierDeRhamCochain.map_map, AlexanderSpanierDeRhamCochain.topOf, Top.map_prod, PerfectoidKunneth.coord] using
    bij_comp ((poly_times D hZ).bij_top (fun _ => half) k) (h.deRham_bijective_of_isIso (hZ.times (isSpace_spec D)) _) (map_sub _)
end ArtinSoluble.L.BerkovichSpaces
