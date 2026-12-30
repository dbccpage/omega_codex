import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Coboundary
namespace ArtinSoluble.Z.K
open Matrix
variable {I T R : Type*} [CommRing R] {d : ℕ}

def cf (t : I → Fin d → R) (s : List I) : R :=
  if h : s.length = d then (Matrix.of fun i j : Fin d => t (s[i.1]'(h ▸ i.2)) j).det else 0

@[simp] theorem cauchyFantappie_ofFn_eq_det (t : I → Fin d → R) (v : Fin d → I) : cf t (.ofFn v) = (Matrix.of fun i j => t (v i) j).det := by
  simp [cf]

theorem cauchyFantappie_map {I' : Type*} (t : I → Fin d → R) (f : I' → I) (s : List I') : cf t (s.map f) = cf (fun i => t (f i)) s := by
  simp [cf]

theorem map_cauchyFantappie {R' : Type*} [CommRing R'] (e : R →+* R') (t : I → Fin d → R) (s : List I) :
    e (cf t s) = cf (fun i j => e (t i j)) s := by
  unfold cf; split_ifs; exacts [e.map_det _, map_zero e]

theorem cauchyFantappie_apply (t : I → Fin d → T → R) (s : List I) (z : T) : cf t s z = cf (fun i j => t i j z) s :=
  map_cauchyFantappie (Pi.evalRingHom (fun _ => R) z) t s

theorem det_mem {σ : Type*} [SetLike σ R] [SubringClass σ R] {S : σ} {C : Matrix (Fin d) (Fin d) R} (h : ∀ i j, C i j ∈ S) :
    C.det ∈ S := by
  rw [det_apply']; exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun _ _ => h _ _)

theorem cauchyFantappie_mem {σ : Type*} [SetLike σ R] [SubringClass σ R] {S : σ} {t : I → Fin d → R} {s : List I}
    (h : ∀ i ∈ s, ∀ j, t i j ∈ S) : cf t s ∈ S := by
  unfold cf; split_ifs; exacts [det_mem fun i j => h _ (List.getElem_mem _) _, zero_mem _]

theorem mul_cauchyFantappie_eq_coboundary {t : I → Fin (d + 1) → R} {a : Fin (d + 1) → R} {s : List I} (l : s.length = d + 1)
    (h : ∀ i ∈ s, ∑ j, t i j * a j = 1) (j : Fin (d + 1)) :
    a j * cf t s = (-1) ^ j.1 * cob (cf fun i j' => t i (j.succAbove j')) s := by
  obtain ⟨v, rfl⟩ := exists_ofFn l
  have h' (i) : ∑ j, a j * t (v i) j = 1 := by simpa only [mul_comm] using h (v i) (List.mem_ofFn.2 ⟨i, rfl⟩)
  rw [cauchyFantappie_ofFn_eq_det, ← smul_eq_mul, ← det_updateCol_sum, det_succ_column _ j, cob_ofFn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [h', pow_add, Matrix.submatrix]; ring

theorem coboundary_cauchyFantappie_eq_zero {t : I → Fin d → R} {a : Fin d → R} {s : List I} (l : s.length = d + 1) (h : ∀ i ∈ s, ∑ j, t i j * a j = 1) :
    cob (cf t) s = 0 := by
  simpa using (mul_cauchyFantappie_eq_coboundary (t := fun i => Fin.cons 0 (t i)) (a := Fin.cons 0 a) l (by simpa [Fin.sum_univ_succ] using h) 0).symm

theorem coboundary_prism_cauchyFantappie {t t' : I → Fin d → R} {a : Fin d → R} {s : List I} (l : s.length = d) (h : ∀ i ∈ s, ∑ j, t i j * a j = 1)
    (h' : ∀ i ∈ s, ∑ j, t' i j * a j = 1) : cob (prism .inl .inr (cf (Sum.elim t t'))) s = cf t' s - cf t s := by
  rw [cob_prism, cauchyFantappie_map, cauchyFantappie_map]
  refine sub_eq_self.2 (prism_mem (S := (⊥ : AddSubgroup R)) fun u hu e => coboundary_cauchyFantappie_eq_zero (a := a) (by omega) fun i hi => ?_)
  obtain ⟨x, hx, rfl | rfl⟩ := hu i hi; exacts [h x hx, h' x hx]

namespace HasSymbol
variable {σ : Type*} [SetLike σ (T → R)] [SubringClass σ (T → R)] {S : List I → σ} {U : List I → Set T}
  {c c' : List I → T → R} {F F' : T → R} {a a' : Fin d → T → R}

theorem mono {S S' : List I → Set (T → R)} {U' : List I → Set T} (h : HasSymbol S U c F a) (hS : ∀ s, S s ⊆ S' s)
    (hU : ∀ s, U' s ⊆ U s) : HasSymbol S' U' c F a :=
  let ⟨t, e, h1, h2, h3, h4⟩ := h
  ⟨t, e, fun i j => hS _ (h1 i j), fun i z hz => h2 i z (hU _ hz), fun s l => hS _ (h3 s l), fun v z hz => h4 v z (hU _ hz)⟩

variable (hS : ∀ ⦃s t⦄, s ⊆ t → ∀ f ∈ S s, f ∈ S t) (hU : ∀ ⦃s t⦄, s ⊆ t → U t ⊆ U s)
include hS

theorem mul (h : HasSymbol (fun s => S s) U c F a) (hF' : F' ∈ S []) : HasSymbol (fun s => S s) U (fun s => F' * c s) (F' * F) a :=
  let ⟨t, e, h1, h2, h3, h4⟩ := h
  ⟨t, fun s => F' * e s, h1, h2, fun s l => mul_mem (hS (List.nil_subset _) _ hF') (h3 s l), fun v z hz => by
    simp only [cob_mul, Pi.mul_apply, h4 v z hz]; ring⟩

include hU

theorem change (h : HasSymbol (fun s => S s) U c F a) (hF : F ∈ S []) {t : I → Fin d → T → R} (t1 : ∀ i j, t i j ∈ S [i])
    (t2 : ∀ i, ∀ z ∈ U [i], ∑ j, t i j z * a j z = 1) : ∃ e : List I → T → R, (∀ s, s.length + 1 = d → e s ∈ S s) ∧
      ∀ s, s.length = d → ∀ z ∈ U s, c s z = F z * cf (fun i j => t i j z) s + cob e s z := by
  obtain ⟨t', e, h1, h2, h3, h4⟩ := h
  refine ⟨fun s => e s + F * prism .inl .inr (cf (Sum.elim t t')) s, fun s l =>
    add_mem (h3 s l) (mul_mem (hS (List.nil_subset _) _ hF) (prism_mem fun u hu _ => cauchyFantappie_mem fun i hi j => ?_)), fun s l z hz => ?_⟩
  · obtain ⟨x, hx, rfl | rfl⟩ := hu i hi; exacts [hS (by simpa) _ (t1 x j), hS (by simpa) _ (h1 x j)]
  have : cob (prism .inl .inr (cf (Sum.elim t t'))) s z = cf (fun i j => t' i j z) s - cf (fun i j => t i j z) s := by
    rw [← coboundary_prism_cauchyFantappie l (fun i hi => t2 i z (hU (by simpa) hz)) fun i hi => h2 i z (hU (by simpa) hz), cob_apply]
    congr 1; ext u
    refine (map_prism (Pi.evalRingHom (fun _ => R) z) _ _ _ _).trans ?_
    simp only [map_cauchyFantappie]; congr 1; ext u; congr 1; ext (_ | _) <;> rfl
  obtain ⟨v, rfl⟩ := exists_ofFn l
  simp only [cob_add, cob_mul, Pi.add_apply, Pi.mul_apply, this, h4 v z hz, cauchyFantappie_ofFn_eq_det]; ring

theorem add (h : HasSymbol (fun s => S s) U c F a) (h' : HasSymbol (fun s => S s) U c' F' a) (hF' : F' ∈ S []) :
    HasSymbol (fun s => S s) U (fun s => c s + c' s) (F + F') a := by
  obtain ⟨t, e, h1, h2, h3, h4⟩ := h
  obtain ⟨e', h5, h6⟩ := h'.change hS hU hF' h1 h2
  exact ⟨t, fun s => e s + e' s, h1, h2, fun s l => add_mem (h3 s l) (h5 s l), fun v z hz => by
    simp only [cob_add, Pi.add_apply, h4 v z hz, h6 _ List.length_ofFn z hz, cauchyFantappie_ofFn_eq_det]; ring⟩

theorem transform (hF : F ∈ S []) (C : Matrix (Fin d) (Fin d) (T → R)) (hC : ∀ i j, C i j ∈ S [])
    (e : ∀ z ∈ U [], ∀ i, a' i z = (C *ᵥ a) i z) {t : I → Fin d → T → R} (t1 : ∀ i j, t i j ∈ S [i])
    (t2 : ∀ i, ∀ z ∈ U [i], ∑ j, t i j z * a' j z = 1) :
    HasSymbol (fun s => S s) U c (F * C.det) a' ↔ HasSymbol (fun s => S s) U c F a := by
  have u1 (i j) : (t i ᵥ* C) j ∈ S [i] :=
    show ∑ l, t i l * C l j ∈ S [i] from sum_mem fun _ _ => mul_mem (t1 _ _) (hS (List.nil_subset _) _ (hC _ _))
  have u2 (i z) (hz : z ∈ U [i]) : ∑ j, (t i ᵥ* C) j z * a j z = 1 := by
    have := congrFun (dotProduct_mulVec (t i) C a) z
    simpa only [dotProduct, Finset.sum_apply, Pi.mul_apply, ← e z (hU (List.nil_subset _) hz), t2 i z hz] using this.symm
  have u3 (v : Fin d → I) (z) : (Matrix.of fun i j => (t (v i) ᵥ* C) j z).det = (Matrix.of fun i j => t (v i) j z).det * C.det z := by
    have : cf (fun i => t i ᵥ* C) (.ofFn v) = cf t (.ofFn v) * C.det := by rw [cauchyFantappie_ofFn_eq_det, cauchyFantappie_ofFn_eq_det, ← det_mul]; rfl
    have := congrFun this z
    rwa [Pi.mul_apply, cauchyFantappie_apply, cauchyFantappie_apply, cauchyFantappie_ofFn_eq_det, cauchyFantappie_ofFn_eq_det] at this
  constructor <;> intro h
  · obtain ⟨e, h1, h2⟩ := h.change hS hU (mul_mem hF (det_mem hC)) t1 t2
    exact ⟨_, e, u1, u2, h1, fun v z hz => by rw [h2 _ List.length_ofFn z hz, cauchyFantappie_ofFn_eq_det, u3, Pi.mul_apply]; ring⟩
  · obtain ⟨e, h1, h2⟩ := h.change hS hU hF u1 u2
    exact ⟨_, e, t1, t2, h1, fun v z hz => by rw [h2 _ List.length_ofFn z hz, cauchyFantappie_ofFn_eq_det, u3, Pi.mul_apply]; ring⟩

theorem self {t : I → Fin d → T → R} (t1 : ∀ i j, t i j ∈ S [i]) (t2 : ∀ i, ∀ z ∈ U [i], ∑ j, t i j z * a j z = 1) (j : Fin d) :
    HasSymbol (fun s => S s) U 0 (a j) a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero j.pos.ne'
  refine ⟨t, fun s => -(-1) ^ j.1 * cf (fun i j' => t i (j.succAbove j')) s, t1, t2, fun s _ =>
    mul_mem (neg_mem (pow_mem (neg_mem (one_mem _)) _)) (cauchyFantappie_mem fun i hi _ => hS (by simpa) _ (t1 i _)), fun v z hz => ?_⟩
  have := mul_cauchyFantappie_eq_coboundary (t := fun i j => t i j z) (List.length_ofFn (f := v))
    (fun i hi => t2 i z (hU (List.cons_subset.2 ⟨hi, List.nil_subset _⟩) hz)) j
  rw [cauchyFantappie_ofFn_eq_det] at this
  rw [this, cob_mul, Pi.mul_apply, cob_apply]; simp [cauchyFantappie_apply]

end HasSymbol
end ArtinSoluble.Z.K
