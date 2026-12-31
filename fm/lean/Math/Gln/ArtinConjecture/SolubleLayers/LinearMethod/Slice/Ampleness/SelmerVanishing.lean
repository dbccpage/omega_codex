import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.Ampleness.ConditionsAboveP
noncomputable section
namespace ArtinSoluble.L.SliceTheory.SliceAmpleness
open Matrix MatRep Function
open G (Distinct New Spec SkewPair rk)
open G.Base (InducedSubgroupH bdd_union bdd_range conj_mem_of_mem)
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {M : Meas X} {κ O O' ι σ : Type} [Field κ] [Infinite κ] [CharP κ p]
  [CommRing O] [CommRing O'] {v : Marked p} {w : ι → Marked p} {z : σ → Marked p} {c : ι → ι} {b : Bool} {F T : Set (Place p)}
  [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] {P : AnticyclotomicAxisPoint M κ}
open Module Submodule
namespace AnticyclotomicAxisPoint

theorem rank_null {V V' : Type} [AddCommGroup V] [Module κ V] [AddCommGroup V'] [Module κ V'] (Y : Submodule κ V) [FiniteDimensional κ Y]
    (f : V →ₗ[κ] V') : finrank κ (Y.map f) + finrank κ ↥(Y ⊓ LinearMap.ker f) = finrank κ Y := by
  rw [← (f ∘ₗ Y.subtype).finrank_range_add_finrank_ker, LinearMap.range_comp, range_subtype, LinearMap.ker_comp, ← map_comap_subtype,
    finrank_map_subtype_eq]

theorem exists_out {V : Type} [AddCommGroup V] [Module κ V] {N Y : Submodule κ V} [FiniteDimensional κ N] (h : finrank κ N < finrank κ Y) :
    ∃ k ∈ Y, k ∉ N := SetLike.not_le_iff_exists.1 fun le => h.not_ge (finrank_mono le)

theorem exists_det {Y} (le : Y ≤ P.Z b P.S) (h : finrank κ (P.B b) + 1 < finrank κ Y) :
    ∃ k ∈ Y, ∃ k' ∈ Y, ∃ γ, P.f₁ γ k * P.f₂ γ k' - P.f₁ γ k' * P.f₂ γ k ≠ 0 := by
  obtain ⟨k, hk, k0⟩ := exists_out (Nat.lt_of_succ_lt h)
  obtain ⟨k', hk', h1⟩ := exists_out (N := P.B b ⊔ κ ∙ k) (Y := Y) ((finrank_add_le_finrank_add_finrank _ _).trans_lt
    (by rwa [finrank_span_singleton fun e : k = 0 => k0 (e ▸ zero_mem _)]))
  have hc : ∀ i : Bool, cond i k' k ∈ P.Z b P.S := by rintro (_ | _); exacts [le hk, le hk']
  have all : ∀ x j, x ∈ values (D := D) (cond · k' k) j := fun x => mem_values hc fun a ha => by
    rw [Fintype.sum_bool, cond_true, cond_false] at ha
    have a1 : a true = 0 := by_contra fun n => h1 ((smul_mem_iff _ n).1
      ((Submodule.add_mem_iff_left _ (mem_sup_right (smul_mem _ _ (mem_span_singleton_self k)))).1 (mem_sup_left ha)))
    have a0 : a false = 0 := by_contra fun n => k0 (by rwa [a1, zero_smul, zero_add, smul_mem_iff _ n] at ha)
    simp [a0, a1]
  refine ⟨k, hk, k', hk', not_forall.1 fun h => ?_⟩
  suffices (1 * 1 - 0 * 1 : κ) = 0 by simp at this
  exact bilinear_mem hc (V := κ) (LinearMap.mk₂ κ (fun x y => x false * y true - x true * y false)
    (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring)) ⊥ h (all (cond · 0 1)) (all 1)

theorem exists_pair {Y : Bool → _} (le : ∀ i, Y i ≤ P.Z b P.S) (h : ∀ i, finrank κ (P.B b) + 1 < finrank κ (Y i)) (hF : G.Bdd F) :
    ∃ v, P.Test v ∧ New F v.w ∧ ∀ i, (Y i).map ((P.fz v).prod (P.fz (cj D v))) = ⊤ := by
  choose k hk k' hk' γ ne using fun i => exists_det (le i) (h i)
  obtain ⟨δ, hδ⟩ : ∃ δ, γ false * δ = γ true := ⟨_, mul_inv_cancel_left _ _⟩
  have lin {k} (hk : k ∈ P.Z b P.S) : ∃ a a' s s' : κ, ∀ n : ℕ, P.f₁ (γ false * δ ^ n) k = a + s * n ∧ P.f₂ (γ false * δ ^ n) k = a' + s' * n := by
    refine ⟨P.f₁ (γ false) k, P.f₂ (γ false) k, k δ (P.idx P.z₀), k (D.cK δ) (-P.idx P.z₀), fun n => ?_⟩
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Nat.cast_succ, mul_add, ← add_assoc, ← ih.1, ← ih.2, pow_succ, ← mul_assoc]
      generalize γ false * δ ^ n = x
      constructor <;> simp [f₁, f₂, cocycle_mul hk, P.U_H b x.2, P.U_H b (γ := D.cK x) (conj_mem_of_mem x.2), add_right_comm]
  have (i : Bool) : ∃ f : Polynomial κ, f.natDegree ≤ 2 ∧ ∀ n : ℕ, f.eval (n : κ) =
      P.f₁ (γ false * δ ^ n) (k i) * P.f₂ (γ false * δ ^ n) (k' i) - P.f₁ (γ false * δ ^ n) (k' i) * P.f₂ (γ false * δ ^ n) (k i) := by
    obtain ⟨a, a', s, s', e⟩ := lin (le i (hk i))
    obtain ⟨d, d', t, t', e'⟩ := lin (le i (hk' i))
    exact ⟨(.C a + .C s * .X) * (.C d' + .C t' * .X) - (.C d + .C t * .X) * (.C a' + .C s' * .X), by compute_degree, by simp [e, e']⟩
  choose f deg e using this
  have f0 (i : Bool) : f i ≠ 0 := fun z => ne i (by have := (e i i.toNat).symm; cases i <;> simpa [z, hδ] using this)
  obtain ⟨n, hn⟩ := not_forall.1 fun h => mul_ne_zero (f0 false) (f0 true) <|
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (ZMod.castHom (dvd_refl p) κ).injective h <|
      (Polynomial.natDegree_mul_le_of_le (deg _) (deg _)).trans_lt (by have := D.seven_le; rw [ZMod.card]; omega)
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective n
  rw [map_natCast, Polynomial.eval_mul, mul_eq_zero, not_or] at hn
  obtain ⟨v, t, new, hv⟩ := P.exists_test (γ false * δ ^ n) P.level.1 hF
  refine ⟨v, t, new, fun i => eq_top_iff'.2 fun x => ?_⟩
  have d : P.fz v (k i) * P.fz (cj D v) (k' i) - P.fz v (k' i) * P.fz (cj D v) (k i) ≠ 0 := by
    simp only [hv (le i (hk i)), hv (le i (hk' i)), ← e]; cases i; exacts [hn.1, hn.2]
  exact (smul_mem_iff _ d).1 ⟨(x.1 * P.fz (cj D v) (k' i) - x.2 * P.fz v (k' i)) • k i + (x.2 * P.fz v (k i) - x.1 * P.fz (cj D v) (k i)) • k' i,
    add_mem (smul_mem _ _ (hk i)) (smul_mem _ _ (hk' i)), by ext <;> simp <;> ring⟩

theorem exists_basis {Y Y'} (le : Y ≤ P.Z b P.S) (le' : Y' ≤ P.Z b P.S) (hB : P.B b ≤ Y) (h : finrank κ Y ≤ finrank κ Y') (hF : G.Bdd F) :
    ∃ m ≤ 1, ∃ (q : Fin m → D.Probe) (σ : Type) (_ : Fintype σ) (z : σ → Marked p), P.Tests F z ∧
      (∀ k ∈ Y, (∀ a, P.fz (Sum.elim (fun i => (q i).toMarked) (pairs D z) a) k = 0) → k ∈ P.B b) ∧
      ∀ s : _ → κ, (∀ k ∈ Y', ∑ a, s a * P.fz (Sum.elim (fun i => (q i).toMarked) (pairs D z) a) k = 0) → ∀ a, s a = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, finrank κ Y = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing Y Y' F with | _ n ih =>
  have := finiteDimensional_of_le le
  have := finiteDimensional_of_le le'
  have none : P.Tests F Empty.elim := ⟨nofun, nofun, nofun⟩
  by_cases! h0 : finrank κ Y ≤ finrank κ (P.B b)
  · exact ⟨0, by simp, Fin.elim0, _, inferInstance, _, none, fun k hk _ => (eq_of_le_of_finrank_le hB h0).ge hk, by simp⟩
  by_cases! h1 : finrank κ Y ≤ finrank κ (P.B b) + 1
  · obtain ⟨k, hk, k0⟩ := exists_out h0
    obtain ⟨k', hk', k0'⟩ := exists_out (h0.trans_le h)
    obtain ⟨q, hq⟩ := P.exists_auxiliaryPrime_eval_ne_zero (b := b) (k := (cond · k' k)) (Bool.rec (le hk) (le' hk')) (Bool.rec k0 k0')
    have := finrank_lt_finrank_of_lt (inf_lt_left.2 fun l : Y ≤ LinearMap.ker (P.fz q.toMarked) => hq false (l hk))
    refine ⟨1, le_rfl, fun _ => q, _, inferInstance, _, none, fun x hx e => (eq_of_le_of_finrank_le (S₂ := Y ⊓ LinearMap.ker (P.fz q.toMarked))
      (le_inf hB fun _ a => ((P.thr_toMarked q b).cobd a).2) (Nat.le_of_lt_succ (this.trans_le h1))).ge ⟨hx, e (.inl 0)⟩, fun s e => ?_⟩
    simpa [show P.fz q.toMarked k' ≠ 0 from hq true] using e k' hk'
  obtain ⟨v, t, new, top⟩ := exists_pair (P := P) (b := b) (Y := (cond · Y' Y)) (Bool.rec le le') (Bool.rec h1 (h1.trans_le h)) hF
  have r := rank_null Y ((P.fz v).prod (P.fz (cj D v)))
  have r' := rank_null Y' ((P.fz v).prod (P.fz (cj D v)))
  rw [show Y.map _ = ⊤ from top false] at r
  rw [show Y'.map _ = ⊤ from top true] at r'
  rw [finrank_top, finrank_prod, finrank_self] at r r'
  obtain ⟨m, hm, q, σ, _, z, tz, inj, ind⟩ := ih (Y := Y ⊓ LinearMap.ker ((P.fz v).prod (P.fz (cj D v))))
    (Y' := Y' ⊓ LinearMap.ker ((P.fz v).prod (P.fz (cj D v)))) _ (by omega) (inf_le_left.trans le) (inf_le_left.trans le')
    (le_inf hB fun _ a => Prod.ext ((t.thr b).cobd a).2 ((t.thr b).conj.cobd a).2) (by omega) (bdd_union hF (bdd_range fun _ : Unit => v.w)) rfl
  refine ⟨m, hm, q, Unit ⊕ σ, inferInstance, Sum.elim (fun _ => v) z, ⟨Sum.rec (fun _ => t) tz.test,
    Sum.rec (fun _ => new) fun s u a => tz.new s u (.inl a), ?_⟩, fun k hk e => ?_, fun s e => ?_⟩
  · rintro (_ | s) (_ | s') e
    exacts [rfl, (tz.new s' _ (.inr ⟨(), rfl⟩) e).elim, (tz.new s _ (.inr ⟨(), rfl⟩) e.symm).elim, congrArg _ (tz.inj e)]
  · exact inj k ⟨hk, Prod.ext (e (.inr (.inl (.inl ())))) (e (.inr (.inr (.inl ()))))⟩
      (Sum.rec (fun i => e (.inl i)) (Sum.rec (fun i => e (.inr (.inl (.inr i)))) fun i => e (.inr (.inr (.inr i)))))
  have s0 := ind (s ∘ Sum.map id (Sum.map .inr .inr)) fun k hk => by
    have : P.fz v k = 0 ∧ P.fz (cj D v) k = 0 := Prod.ext_iff.1 hk.2
    simpa [this] using e k hk.1
  simp at s0
  have (x y : κ) : s (.inr (.inl (.inl ()))) * x + s (.inr (.inr (.inl ()))) * y = 0 := by
    obtain ⟨k, hk, a⟩ := (top true).ge (mem_top (x := (x, y)))
    have : P.fz v k = x ∧ P.fz (cj D v) k = y := Prod.ext_iff.1 a
    simpa [s0, this] using e k hk
  simpa [s0, Unique.forall_iff] using And.intro (this 1 0) (this 0 1)

theorem Cond.finrank_le (C : P.Cond b) (e) :
    finrank κ ↥(P.Z b P.S ⊓ LinearMap.ker (C.L e)) ≤ finrank κ ↥(P.Z b P.S ⊓ LinearMap.ker (C.L' !e)) := by
  have h1 := rank_null (P.Z b P.S ⊓ LinearMap.ker (C.L e)) (C.L !e)
  have h2 := rank_null (P.Z b P.S) (C.L' !e)
  have h3 := C.half (P.Z b P.S ⊓ LinearMap.ker (C.L e) ⊓ LinearMap.ker (C.L !e)) (fun _ h => h.1.1) fun t k h => by
    obtain rfl | rfl := t.eq_or_eq_not e; exacts [h.1.2, h.2]
  have h4 := Subspace.finrank_add_finrank_dualAnnihilator_eq ((P.Z b P.S).map (C.L' !e))
  have h5 : ((P.Z b P.S ⊓ LinearMap.ker (C.L e)).map (C.L !e)).map (dotProductEquiv κ _).toLinearMap ≤ ((P.Z b P.S).map (C.L' !e)).dualAnnihilator := by
    rintro _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    rw [mem_dualAnnihilator]
    rintro _ ⟨k, hk, rfl⟩
    simpa using C.recip (w := Empty.elim) (c := id) ⟨nofun, nofun, nofun⟩ nofun (cocycles_le_cocyclesRamifiedAtLines hh.1) (cocycles_le_cocyclesRamifiedAtLines hk) hh.2
  replace h5 := finrank_mono h5
  rw [LinearEquiv.finrank_map_eq] at h5
  rw [finrank_pi] at h4
  omega

theorem Cond.exists_kurihara_ne_zero (C : P.Cond b) (e) (hF : G.Bdd F) : ∃ m ≤ 1, ∃ (q : Fin m → D.Probe) (σ : Type) (_ : Fintype σ) (_ : DecidableEq σ)
    (z : σ → Marked p), P.Tests F z ∧ (M.sys e b .K).kurihara₂ P.x.tw (Sum.elim (fun i => (q i).toMarked) (pairs D z)) .univ ≠ 0 := by
  classical
  obtain ⟨m, hm, q, σ, _, z, tz, inj, ind⟩ := exists_basis (P := P) (b := b) inf_le_left inf_le_left
    (le_inf (by rintro _ ⟨x, rfl⟩; exact IsContCocycle.cobd ((P.isRep b).cont.orbit (M := κ) x) fun g h => by simp [(P.isRep b).unr g h]) (C.cobd e)) (C.finrank_le e) hF
  have n := norm_lines (q := q) (fun _ _ _ => by omega) tz.isPairs
  have t : ∀ a, P.PassesThroughLine₂ b (Sum.elim (fun i => (q i).toMarked) (pairs D z) a) := Sum.rec (fun _ => P.thr_toMarked _ b) (tz.thr b)
  refine ⟨m, hm, q, σ, _, _, z, tz, ((C.num n.distinct t e).ne_zero _).2 fun k hk h0 hf => ?_⟩
  simp only [Finset.mem_univ, if_true] at hf
  refine inj k ⟨mem_of_sz n.distinct t hk (n.invol.surjective.forall.2 (ind _ fun k' hk' => ?_)), h0⟩ hf
  rw [← n.invol.bijective.sum_comp]
  simpa only [hf, n.invol _, zero_mul, add_zero, LinearMap.mem_ker.1 hk'.2, dotProduct_zero] using (C.recip n t hk (cocycles_le_cocyclesRamifiedAtLines hk'.1) h0).symm

end AnticyclotomicAxisPoint
end ArtinSoluble.L.SliceTheory.SliceAmpleness
