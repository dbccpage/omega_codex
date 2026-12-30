import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Bundles.Enlargement
import Gln.ArtinConjecture.SolubleLayers.Algebra.Presentations.FittingIdealRelations
namespace ArtinSoluble.R.Divides
open Bundle RelFitting
variable {R A P G : Type} [CommRing R] [CommRing A] [Algebra R A] [Group G] {u : R}
  (W : Bundle u P G) (N : Subgroup G) (Q : Finset P) {Q' : Finset P} {T : Submonoid R} {m : ℕ}

def InFitt (η : G →* A) (I : Ideal A) : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module R E] [Module A E] [IsScalarTower R A E] (v : P ⊕ P → G → E),
    W.Mem N Q v → (∀ q g, v (.inl q) g = 0) → (∀ g, η g • act g v = v) →
    (∀ E' : Submodule A E, (∀ i g, v i g ∈ E') → E' = ⊤) → I ≤ fitt A E

def Annihilates [Fintype (G ⧸ N)] (m : ℕ) (x : Q ⊕ Q → G ⧸ N → R) : Prop :=
  ∀ w ∈ W.lat Q m, IsFn N (Q.disjSum Q) w → u ^ m ∣ ∑ i, ∑ g, x i g * w (i.map (↑) (↑)) g.out

variable {W N Q} {η : G →* A} {I : Ideal A}

theorem inFitt_enlarge (h : W.EnlargeOn N Q Q' T) (hu : algebraMap R A (u ^ m) = 0)
    (hT : ∀ t ∈ T, IsUnit (algebraMap R A t)) : InFitt W N Q η I ↔ InFitt W N Q' η I := by
  constructor <;> intro H E _ _ _ _ v hv hs he hg <;> have hE : Lives u m T E := .of_algebra A hu hT
  · refine H E _ (h.mem_cut hE hv fun q _ => hs q) (fun q g => by simp [cut, hs])
      (fun g => by rw [← cut_act, ← cut_smul, he]) fun E' hE' => hg E' fun i g => ?_
    have := h.eq_zero (m := m) (.of_algebra A hu hT) (hv.push (E'.mkQ.restrictScalars R))
      (by simp [hs]) (by rw [cut_push (map_zero _)]; funext i g; simpa using hE' i g)
    simpa using congrFun₂ this i g
  · refine H E _ (h.extend_mem hE hv) (fun q g => (h.extend_inl hE hv q g).trans (hs q g))
      (fun g => ?_) fun E' hE' => hg E' fun i g => ?_
    · conv_rhs => rw [← he g]
      rw [← h.extend_act hE hv]
      exact (h.extend_push hE h hE le_rfl le_rfl (DistribSMul.toLinearMap R E (η g)) (hv.act g)).symm
    · rw [← h.cut_extend hE hv, cut]
      split_ifs
      exacts [hE' i g, zero_mem _]

theorem mem_of_annihilates [Fintype (G ⧸ N)] {B} (h : W.SplitOn B N Q T) {E : Type} [AddCommGroup E]
    [Module R E] (hE : Lives u m T E) {v : P ⊕ P → G → E} (hv : IsFn N (Q.disjSum Q) v)
    (H : ∀ x, Annihilates W N Q m x → ∑ i, ∑ g, x i g • v (i.map (↑) (↑)) g.out = 0) : W.Mem N Q v := by
  obtain ⟨t, ht, π, hπ⟩ := h.out m
  let e : Q ⊕ Q → Q.disjSum Q := fun i => ⟨i.map (↑) (↑), by cases i <;> simp⟩
  have he : e.Bijective := ⟨fun a b h => Subtype.val_injective.sumMap Subtype.val_injective congr($h.1), by
    rintro ⟨a | a, ha⟩
    exacts [⟨.inl ⟨a, by simpa using ha⟩, rfl⟩, ⟨.inr ⟨a, by simpa using ha⟩, rfl⟩]⟩
  have key : ∀ (M : Type) [AddCommGroup M] [Module R M] (w : P ⊕ P → G → M), IsFn N (Q.disjSum Q) w → ∀ j h,
      ∑ i, ∑ g : G ⧸ N, (π (delta R (e i, g)) j h - t * delta R (e i, g) j h) • w (i.map (↑) (↑)) g.out =
      op (fun a : Q.disjSum Q × G ⧸ N => π (delta R a)) w j h - t • w j h := by
    intro M _ _ w hw j h
    rw [← congrFun₂ (hw.sum_delta (R := R)) j h]
    simp only [op_apply, Finset.sum_apply, tens_apply, Finset.smul_sum, ← Finset.sum_sub_distrib,
      Fintype.sum_prod_type, sub_smul, mul_smul]
    exact Fintype.sum_bijective e he _ _ fun _ => rfl
  have h1 : op (fun a : Q.disjSum Q × G ⧸ N => π (delta R a)) v = t • v := by
    funext j g
    refine sub_eq_zero.1 ((key E v hv j g).symm.trans (H _ fun w hw hf => ?_))
    have := key R w hf j g
    rw [op_delta _ hf] at this
    exact (hπ.fix m le_rfl w hw hf j g).trans this.symm.dvd
  have h2 : W.Mem N Q (t • v) := by
    rw [← h1, op_apply]
    exact (W.sec R N Q E).sum_mem fun a _ => Mem.tens (hπ.mem _) (hπ.isFn _) (hE.kill _)
  convert h2.push (hE.div ht)
  funext i g
  simp

theorem InFitt.le [Fintype (G ⧸ N)] [DecidableEq P] (H : InFitt W N Q η I) {B} (h : W.SplitOn B N Q T)
    (hu : algebraMap R A (u ^ m) = 0) (hT : ∀ t ∈ T, IsUnit (algebraMap R A t)) (hη : ∀ n ∈ N, η n = 1)
    {I' : Ideal A} (hI : ∀ x : Q → Q ⊕ Q → G ⧸ N → R, (∀ i, Annihilates W N Q m (x i)) →
      (Matrix.of fun i j => ∑ g, x i (.inr j) g • η g.out).det ∈ I') : I ≤ I' := by
  let L : Set (Q → A) := {r | ∃ x, Annihilates W N Q m x ∧ r = fun j => ∑ g, x (.inr j) g • η g.out}
  have key : ∀ (E : Type) [AddCommGroup E] [Module R E] [Module A E] [IsScalarTower R A E] (e : Q → E),
      Solves L e → Submodule.span A (Set.range e) = ⊤ → I ≤ fitt A E := by
    intro E _ _ _ _ e he hs
    refine H E (fun i g => η g • Sum.elim (fun _ : P => (0 : E)) (fun q => if h : q ∈ Q then e ⟨q, h⟩ else 0) i)
      (mem_of_annihilates (m := m) h (.of_algebra A hu hT) ⟨?_, fun i g n hn => by simp [hη n hn]⟩
        fun x hx => ?_) (by simp) (fun g => ?_) fun E' hE' => ?_
    · rintro (q | q) hq g
      · simp
      · have : q ∉ Q := by simpa using hq
        simp [this]
    · simpa [Finset.sum_smul] using he _ ⟨x, hx, rfl⟩
    · funext i h
      simp only [Pi.smul_apply, act_apply, smul_smul, ← map_mul, mul_inv_cancel_left]
    · rw [eq_top_iff, ← hs, Submodule.span_le]
      rintro _ ⟨q, rfl⟩
      simpa using hE' (.inr q) 1
  refine (key _ _ (solves_gen L) (span_gen L)).trans ?_
  rw [fitt_quot, minorIdeal, Ideal.span_le]
  rintro _ ⟨M, hM, rfl⟩
  choose x hx hMx using hM
  rw [show M = Matrix.of fun i j => ∑ g, x i (.inr j) g • η g.out from funext hMx]
  exact hI x hx

end ArtinSoluble.R.Divides
