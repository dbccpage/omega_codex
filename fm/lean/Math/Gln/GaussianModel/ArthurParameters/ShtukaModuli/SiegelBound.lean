import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Curves

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier
open Matrix Cartan Word Chevalley Ground
open scoped MatrixGroups LaurentSeries PowerSeries
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}
  [CommRing R] [Algebra 𝔊.k R] [IsReduced R] [CommRing S] [Algebra 𝔊.k S] [IsReduced S] {w : List C.Node} {𝔖 : Setup G 𝔊 w}
open RamanujanBound Variety Monomials

theorem exists_leader {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] (h : σ → ℕ) {A : Set (σ →₀ ℕ)} (ne : A.Nonempty) :
    ∃ j, ∃ β ∈ A, (∀ i, β i * h i ≤ β j * h j) ∧ ∀ α ∈ A, (∀ i ≠ j, α i ≤ β i) → β ≤ α := by
  obtain ⟨a, ma⟩ := ne
  obtain ⟨b, le, min⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ A) a ma
  obtain ⟨j, top⟩ := Finite.exists_max fun i => b i * h i
  let B := {α ∈ A | ∀ i ≠ j, α i ≤ b i}
  let M (α : σ →₀ ℕ) := toLex (∑ i ∈ {j}ᶜ, α i, α j)
  obtain ⟨β, mβ, least⟩ : ∃ β ∈ B, ∀ α ∈ B, M β ≤ M α := ⟨_, Function.argminOn_mem M B ⟨b, min.1, by simp⟩, fun _ m => Function.argminOn_le M B m⟩
  have big : b j ≤ β j := (le_total _ _).elim id fun l => min.2 mβ.1 (fun i => (eq_or_ne i j).elim (· ▸ l) (mβ.2 i)) j
  refine ⟨j, β, mβ.1, fun i => (eq_or_ne i j).elim (fun e => by rw [e]) fun e => by grw [mβ.2 i e, top i, big], fun α m l i => ?_⟩
  have sum : ∀ i ∈ ({j}ᶜ : Finset σ), α i ≤ β i := by simpa
  obtain ⟨e, last⟩ := (Prod.Lex.toLex_le_toLex.1 (least α ⟨m, fun i e => (l i e).trans (mβ.2 i e)⟩)).resolve_left (Finset.sum_le_sum sum).not_gt
  exact (eq_or_ne i j).elim (· ▸ last) fun ne => ((Finset.sum_eq_sum_iff_of_le sum).1 e.symm i (by simpa)).ge

theorem exists_dominant (w : List C.Node) : ∃ (h : Fin w.length → ℕ) (Q : ℕ), (∀ i, 0 < h i) ∧ ∀ 𝔊 : Ground, Q ≤ 𝔊.q → ∀ j (β : Fin w.length →₀ ℕ),
    (∀ i, β i * h i ≤ β j * h j) → (β j : ℤ) ≤ 𝔊.q * β j + ∑ i, meet 𝔊 w i j * β.erase j i := by
  obtain ⟨B, hB⟩ := Finite.exists_le fun p : Fin w.length × Fin w.length => (w[p.1].aff.root.wt ⬝ᵥ w[p.2].aff.root.co).natAbs
  obtain ⟨b, hb⟩ := exists_gt (2 * w.length * B)
  have pos := hb.pos
  refine ⟨fun i => b ^ (w.length - i), b ^ (w.length + 1), fun _ => by positivity, fun 𝔊 large j β top => ?_⟩
  have term (i) : b * (meet 𝔊 w i j * β.erase j i).natAbs ≤ B * (𝔊.q * β j) := by
    obtain l | rfl | l := lt_trichotomy i j
    · have : b * β i ≤ β j := Nat.le_of_mul_le_mul_right (c := b ^ (w.length - j))
        (le_trans (by rw [mul_comm b, mul_assoc, ← pow_succ']; dsimp only; gcongr; omega) (top i)) (by positivity)
      grw [← this, ← hB (i, j)]; simp [meet, l, l.ne, Int.natAbs_mul]; linarith
    · simp
    · have : β i ≤ β j * b ^ w.length := (Nat.le_mul_of_pos_right _ (by positivity)).trans ((top i).trans (by dsimp only; gcongr; omega))
      simp only [meet, l.ne', l.not_gt, Int.natAbs_mul, ite_false, one_mul, Finsupp.erase_ne l.ne', Int.natAbs_natCast]
      grw [this, hB (i, j), ← large]; exact le_of_eq (by ring)
  have : ∑ _ : Fin w.length, -(B * (𝔊.q * β j) : ℤ) ≤ b * ∑ i, meet 𝔊 w i j * β.erase j i := by
    rw [Finset.mul_sum]; gcongr with i
    have := term i; zify at this; nlinarith [neg_abs_le (meet 𝔊 w i j * β.erase j i)]
  rw [Fin.sum_const, nsmul_eq_mul] at this
  have two : (2 : ℤ) ≤ 𝔊.q := mod_cast 𝔊.F₀.one_lt_q
  zify at hb
  refine le_of_mul_le_mul_left ?_ (Int.natCast_pos.2 pos)
  linarith [mul_le_mul_of_nonneg_right hb.le (by positivity : (0 : ℤ) ≤ 𝔊.q * β j), mul_le_mul_of_nonneg_right two (by positivity : (0 : ℤ) ≤ b * β j)]

@[simp] theorem Still.path_chamber (o : Still 𝔖) (j) : o.path.ch j = o.g := by simp [path, Shtuka.ch, Shtuka.rel, chain_one, o.fix]

variable (𝔖) in
theorem Still.exists_finset : ∃ S : Finset (Path 𝔊.k 𝔖), ∀ o : Still 𝔖, ∃ z ∈ S, ∃ δ ∈ 𝔖.Γ, z.Moves δ o.path := by
  obtain ⟨S, fin, -, h⟩ := 𝔖.lattice.cocompact
  choose v mv i mi e using fun o : Still 𝔖 => (𝔊.isFrobenius 𝔊.k).exists_chamber G o.mem (show _ * 𝔊.σ o.g ∈ _ by simp [o.fix])
  choose γ mγ s ms k mk ev using fun o => h _ (mv o)
  have := fin.to_subtype
  let F (o : Still 𝔖) : S × (n → n → 𝔊.F.𝔽) := (⟨s o, ms o⟩, fun a b => IsLocalRing.residue _ (k o a b))
  refine ⟨(Set.finite_range fun c => (Set.rangeSplitting F c).path).toFinset, fun o => ⟨_, (Set.Finite.mem_toFinset _).2 ⟨⟨F o, o, rfl⟩, rfl⟩, ?_⟩⟩
  have same := Set.apply_rangeSplitting F ⟨F o, o, rfl⟩
  dsimp only at same ⊢
  generalize Set.rangeSplitting F _ = o' at same
  have : 𝔊.incl (.map (algebraMap _ (𝔊.Δ 𝔊.k)) ((k o')⁻¹ * k o)) ∈ G.I (𝔊.disc 𝔊.k) := by
    refine (G.map_mem_I _).2 ⟨G.map_mem_scheme _ (G.points_le_scheme (mul_mem (inv_mem (mk _)) (mk _))), Set.mem_of_eq_of_mem ?_ (one_mem (G.P _ _))⟩
    simp only [map_mul, map_inv, inv_mul_eq_one]
    ext a b
    refine Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ((map_dvd (algebraMap _ (𝔊.Δ 𝔊.k)) (𝔊.F.residue_eq_zero.1 ?_)).trans (map_sub _ (k o' a b) (k o a b)).dvd))
    rw [map_sub, sub_eq_zero]; exact congr(($same).2 a b)
  have comm (k : GL n 𝔊.F.O) : 𝔊.incl (.map (algebraMap _ (𝔊.Δ 𝔊.k)) k) = 𝔊.const _ (.map (algebraMap _ _) k) := by ext; exact (algebraMap_field _).symm
  refine ⟨γ o * (γ o')⁻¹, mul_mem (mγ _) (inv_mem (mγ _)), fun j _ => ?_⟩
  convert mul_mem (mul_mem (inv_mem (mi o')) this) (mi o) using 1
  simp [comm, e, ev, const, show s o' = s o from congr(($same).1.1), mul_assoc]

theorem siegel (G : Chevalley C n) (w : List C.Node) : ∃ Q, ∀ (𝔊 : Ground) (𝔖 : Setup G 𝔊 w) (E : Embedding 𝔖), Q ≤ 𝔊.q → ∀ g, ∃ K : ℕ, ∀ (m : ℕ) f,
    Germs.IsFormal E.germ (m • g) f → (∀ o : Still 𝔖, (K * m : ℕ) < (f o.path).order) → ∀ o : Still 𝔖, f o.path = 0 := by
  obtain ⟨h, Q, pos, dom⟩ := exists_dominant w
  refine ⟨Q, fun 𝔊 𝔖 E large g => ?_⟩
  obtain ⟨K, hK⟩ := Finite.exists_le fun j => (E.weight g j * ((𝔊.q - 1) * 𝔊.q : ℕ)).natAbs * h j
  refine ⟨w.length * K, fun m f formal deep o => IsNilpotent.eq_zero ⟨𝔊.q, MvPowerSeries.ext fun α => by_contra fun ne => ?_⟩⟩
  obtain ⟨β, ⟨o, ne⟩, low⟩ : ∃ β, (∃ o : Still 𝔖, (f o.path ^ 𝔊.q).coeff β ≠ 0) ∧ ∀ i, β i ≤ K * m := by
    cases isEmpty_or_nonempty (Fin w.length)
    · exact ⟨α, ⟨o, ne⟩, isEmptyElim⟩
    obtain ⟨j, β, ⟨o, ne⟩, top, leads⟩ := exists_leader h (A := {α | ∃ o : Still 𝔖, (f o.path ^ 𝔊.q).coeff α ≠ 0}) ⟨α, o, ne⟩
    have : β j ≤ m * (E.weight g j * ((𝔊.q - 1) * 𝔊.q : ℕ)).natAbs := by
      have := Embedding.zeros_le formal (fun o α ne => leads α ⟨o, ne⟩) ne
      rw [excess, map_nsmul, Pi.smul_apply, nsmul_eq_mul, mul_assoc] at this
      generalize E.weight g j * _ = D at this ⊢
      zify; nlinarith [dom 𝔊 large j β top, neg_abs_le D]
    exact ⟨β, ⟨o, ne⟩, fun i => (Nat.le_mul_of_pos_right _ (pos i)).trans ((top i).trans (by grw [this, mul_assoc, hK j, mul_comm]))⟩
  refine (deep o).not_ge (le_trans ?_ ((MvPowerSeries.order_le ne).trans (Nat.cast_le.2 ?_)))
  · exact pow_sub_one_mul q_pos.ne' (f o.path) ▸ le_add_self.trans MvPowerSeries.le_order_mul
  · simpa [Finsupp.degree_eq_sum, mul_assoc] using Finset.sum_le_sum (s := .univ) fun i _ => low i

end ArthurParameters.Carrier
