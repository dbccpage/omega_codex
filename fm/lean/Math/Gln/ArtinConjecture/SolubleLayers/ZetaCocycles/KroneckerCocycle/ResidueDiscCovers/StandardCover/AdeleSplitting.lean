import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.StandardCover.Completions
noncomputable section
open Matrix NumberField Filter Topology Function
namespace ArtinSoluble.Z.K.ResidueDiscCover.StandardCover.AdeleSplitting
open C.Rec (Emb Unif)
open Ad (ev val)
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [hp : Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {n J : Type} [Fintype n] [Fintype J]
  {F : J → Fld k ι} {P Q S : Set (Pl k)} {x y t : n → Af k} {m : ℕ}
open Classical

theorem mem_zeroAt : y ∈ zeroAt Q ↔ ∀ i, ∀ w ∈ Q, ev w (y i) = 0 := Iff.rfl

theorem idem_zeroAt (y : n → Af k) : idem Qᶜ • y ∈ zeroAt Q := mem_zeroAt.2 fun i w h => by simp [Ad.ev_idem, h]

variable (h : Lists F Q)
include h

theorem w_mem (j) : (F j).w ∈ Q := h.range.le ⟨j, rfl⟩

theorem glue (u : n → Af k) (b : ∀ a : n × J, (F a.2).K) :
    ∃ v : n → Af k, (∀ i, ∀ w ∉ Q, ev w (v i) = ev w (u i)) ∧ ∀ a : n × J, (F a.2).j (v a.1) = b a := by
  choose c hc using fun a : n × J => (F a.2).onto (b a)
  refine ⟨fun i => idem Qᶜ * u i + ∑ j, idem {(F j).w} * c (i, j), fun i w m => ?_, fun a => by simp [j_idem, w_mem h, h.inj.eq_iff, hc]⟩
  simp [Ad.ev_idem, m, fun j => (ne_of_mem_of_not_mem (w_mem h j) m).symm]

theorem box_iff : y ∈ box S x m ↔ y ∈ box (S \ Q) x m ∧
    ∀ a : n × J, (F a.2).w ∈ S → ‖(F a.2).j (y a.1) - (F a.2).j (x a.1)‖ ≤ ‖(m : (F a.2).K)‖ := by
  have (G : Fld k ι) (x y) : ‖G.j y - G.j x‖ ≤ ‖(m : G.K)‖ ↔ val G.w (y - x) ≤ G.w.valuation k m := by
    rw [← map_sub, ← map_natCast G.j, norm_le, Ad.val_nat]
  simp only [Ad.mem_box, this]
  refine ⟨fun e => ⟨fun i w m => e i w m.1, fun a => e _ _⟩, fun e i w m => ?_⟩
  by_cases q : w ∈ Q
  · obtain ⟨j, rfl⟩ := h.range.ge q; exact e.2 (i, j) m
  · exact e.1 i w ⟨m, q⟩

theorem exists_homeo : ∃ s : zeroAt (n := n) Qᶜ ≃ₜ ∀ a : n × J, (F a.2).K, ∀ x a, s x a = (F a.2).j (x.1 a.1) := by
  choose v z e using glue (n := n) h 0
  have key {x y : n → Af k} (a : x ∈ zeroAt Qᶜ) (b : y ∈ zeroAt Qᶜ) (m : ℕ) : y ∈ box (.univ \ Q) x m :=
    (Ad.box_congr fun i w k => (b i w k.2).trans (a i w k.2).symm).2 (Ad.mem_box_self _ _)
  refine ⟨⟨⟨fun x a => (F a.2).j (x.1 a.1), fun b => ⟨v b, z b⟩, fun x => Subtype.ext (funext fun i => Ad.ev_ext fun w => ?_), fun b => funext (e b)⟩,
    continuous_pi fun a => (continuous_j _).comp ((continuous_apply _).comp continuous_subtype_val),
    .subtype_mk (continuous_iff_continuousAt.2 fun b => (hasBasis_box _).tendsto_right_iff.2 fun m m0 => ?_) _⟩, fun _ _ => rfl⟩
  · simpa [Ad.val_eq, sub_eq_zero] using Ad.mem_box.1 ((box_iff h).2 ⟨key x.2 (z fun a => (F a.2).j (x.1 a.1)) 0, fun a _ => by simp [e]⟩) i w trivial
  filter_upwards [eventually_all.2 fun a => ((continuous_apply a).tendsto b).eventually
    (eventually_norm_sub_lt _ (norm_pos_iff.2 (Nat.cast_ne_zero.2 m0 : (m : (F a.2).K) ≠ 0)))] with c l
  exact (box_iff h).2 ⟨key (z _) (z _) m, fun a _ => by rw [e, e]; exact (l a).le⟩

theorem psi_split {z} (hz : IsRoots k ι z) (hy : y ∈ zeroAt Q) (ht : t ∈ zeroAt Qᶜ) (u : n → Af k) :
    ι (psi k (idem P * (u ⬝ᵥ (y + t)))) = ι (psi k (idem (P \ Q) * (u ⬝ᵥ y))) *
      ∏ a : n × J, if (F a.2).w ∈ P then C.Rec.psi z ((F a.2).j (u a.1) * (F a.2).j (t a.1)) else 1 := by
  have : idem P * (u ⬝ᵥ (y + t)) = idem (P \ Q) * (u ⬝ᵥ y) + ∑ a : n × J, idem {(F a.2).w} * (idem P * (u a.1 * t a.1)) := Ad.ev_ext fun w => by
    by_cases m : w ∈ P; swap; · simp [Ad.ev_idem, m]
    by_cases q : w ∈ Q
    · obtain ⟨j, rfl⟩ := h.range.ge q
      simp [Ad.ev_idem, m, dotProduct, mem_zeroAt.1 hy _ _ q, h.inj.eq_iff, Fintype.sum_prod_type]
    · simp [Ad.ev_idem, m, q, dotProduct, mem_zeroAt.1 ht _ _ q]
  have s (f : n × J → Af k) : psi k (∑ a, f a) = ∏ a, psi k (f a) := map_prod (psi k).toMonoidHom (fun a => Multiplicative.ofAdd (f a)) _
  rw [this, AddChar.map_add_eq_mul, map_mul, s, map_prod]
  refine congrArg _ (Finset.prod_congr rfl fun a _ => ?_)
  rw [← hz, map_mul, map_mul, j_idem]; split_ifs
  exacts [by rw [one_mul], C.Rec.LF.psi_eq_one z (by simp)]

theorem vol_split (hm : m ≠ 0) : ∏ᶠ w ∈ P, FinitePlace.mk w (m : k) =
    (∏ᶠ w ∈ P \ Q, FinitePlace.mk w (m : k)) * ∏ j, if (F j).w ∈ P then FinitePlace.mk (F j).w (m : k) else 1 := by
  have fin : (mulSupport fun w : Pl k => FinitePlace.mk w (m : k)).Finite :=
    Set.Finite.preimage (f := FinitePlace.mk) (fun _ _ _ _ => FinitePlace.mk_eq_iff.1) (FinitePlace.hasFiniteMulSupport (Nat.cast_ne_zero.2 hm : (m : k) ≠ 0))
  rw [← finprod_mem_inter_mul_diff' Q (fin.inter_of_right P), mul_comm, ← Finset.prod_filter, ← finprod_mem_coe_finset,
    ← finprod_mem_image (f := fun w : Pl k => FinitePlace.mk w (m : k)) h.inj.injOn]
  refine congrArg _ (finprod_mem_congr ?_ fun _ _ => rfl)
  rw [← h.range, ← Set.image_preimage_eq_inter_range]; simp [Set.preimage]

theorem schwartz_add {z} (hz : IsRoots k ι z) (hm : m ≠ 0) (hy : y ∈ zeroAt Q) (ht : t ∈ zeroAt Qᶜ) :
    ι (schwartz P x m (y + t)) = ι (schwartz (P \ Q) (idem Qᶜ • x) m y) *
      ∏ a : n × J, (F a.2).localSchwartzFactor z ((F a.2).w ∈ P) (x a.1) m ((F a.2).j (t a.1)) := by
  have sp := psi_split (P := P) h hz hy ht
  have p0 (G : Fld k ι) : C.Rec.psi z (0 : G.K) = 1 := C.Rec.LF.psi_eq_one z (by simp)
  have dot {u v : n → Af k} (e : ∀ i, ∀ w ∉ Q, ev w (v i) = ev w (u i)) : v ⬝ᵥ y = u ⬝ᵥ y :=
    Finset.sum_congr rfl fun i _ => Ad.ev_ext fun w => by by_cases q : w ∈ Q <;> simp [mem_zeroAt.1 hy i w, e i w, q]
  let A (a : n × J) := (F a.2).w ∉ P → ‖(F a.2).j (t a.1) - (F a.2).j (x a.1)‖ ≤ ‖(m : (F a.2).K)‖
  let B (a : n × J) := (F a.2).w ∈ P → ∀ c : (F a.2).K, ‖c‖ ≤ ‖(m : (F a.2).K)‖ → C.Rec.psi z (c * (F a.2).j (t a.1)) = 1
  have mem : y + t ∈ coset P x m ↔ y ∈ coset (P \ Q) (idem Qᶜ • x) m ∧ ∀ a, A a ∧ B a := by
    rw [forall_and]; refine (and_congr ?_ ?_).trans and_and_and_comm
    · have y0 (j i) := j_zero (F j) (hy i _ (w_mem h j))
      rw [box_iff h, box_iff h (y := y), show (P \ Q)ᶜ \ Q = Pᶜ \ Q by grind]
      refine and_congr (Iff.trans ?_ (and_iff_left (by simp [y0, j_idem, w_mem h])).symm) (by simp [A, y0])
      simp only [Ad.mem_box]
      exact forall₃_congr fun i w q => by simp [Ad.val_eq, mem_zeroAt.1 ht i w q.2, Ad.ev_idem, q.2]
    simp only [← map_eq_one_iff ι ι.injective, sp]
    refine ⟨fun H => ⟨fun u hu => ?_, fun a ha c hc => ?_⟩, fun H u hu => ?_⟩
    · obtain ⟨v, e, j⟩ := glue h u 0
      simpa [j, dot e, p0] using H v ((box_iff h).2 ⟨(Ad.box_congr fun i w q => e i w q.2).2 ((box_iff h).1 hu).1, fun a _ => by simp [j]⟩)
    · obtain ⟨v, e, j⟩ := glue h 0 (Pi.single a c)
      have := H v ((box_iff h).2 ⟨(Ad.box_congr fun i w q => e i w q.2).2 (Ad.mem_box_self _ _), fun b _ => by
        rcases eq_or_ne b a with rfl | q; exacts [by simpa [j] using hc, by simp [j, q]]⟩)
      rw [Fintype.prod_eq_single a fun b q => by simp [j, q, p0]] at this
      simpa [dot e, j, ha] using this
    · rw [H.1 u hu, one_mul]
      exact Finset.prod_eq_one fun a _ => ite_eq_right_iff.2 fun q => H.2 a q _ (by simpa using ((box_iff h).1 hu).2 a trivial)
  have loc (a : n × J) : (F a.2).localSchwartzFactor z ((F a.2).w ∈ P) (x a.1) m ((F a.2).j (t a.1)) = if A a ∧ B a then
      ι (if (F a.2).w ∈ P then FinitePlace.mk (F a.2).w (m : k) else 1 : ℝ) *
        if (F a.2).w ∈ P then C.Rec.psi z ((F a.2).j ((-x) a.1) * (F a.2).j (t a.1)) else 1 else 0 := by
    rw [Fld.localSchwartzFactor, fourier_eq _ z hm]
    by_cases q : (F a.2).w ∈ P <;> simp only [q, if_true, if_false, Fld.ball] <;>
      exact (Set.indicator_apply _ _ _).trans (if_congr (by simp [A, B, q]) (by simp) rfl)
  simp only [loc, Fintype.prod_ite_zero, schwartz, Set.indicator_apply, apply_ite ι, map_zero, ite_zero_mul_ite_zero]
  rw [Fintype.prod_ite_zero (p := fun a => A a ∧ B a), ite_zero_mul_ite_zero]
  refine if_congr mem ?_ rfl
  simp only [dot (u := x) (v := idem Qᶜ • x) fun i w q => by simp [Ad.ev_idem, q], map_mul, ← mul_neg, ← neg_dotProduct]
  rw [sp, Finset.prod_mul_distrib, mul_mul_mul_comm, vol_split h hm]
  simp only [Fintype.prod_prod_type, Finset.prod_const, Finset.card_univ, Complex.ofReal_mul, Complex.ofReal_prod, map_pow, map_mul, map_prod, mul_pow]

end ArtinSoluble.Z.K.ResidueDiscCover.StandardCover.AdeleSplitting
