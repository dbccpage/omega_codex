import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Assembly.FamilyStatements

open Polynomial Filter Topology
namespace MumfordTateTateForms.LG.LevelRing.I
variable {k F : Type} [Field k] [NormedField F] [Algebra k F]

theorem tend_poly {R α : Type} [CommRing R] {G : Filter α} {ψ : α → R →+* F} {ι : R →+* F} {s : α → F} {s₀ : F}
    (h : ∀ r, Tendsto (fun a => ψ a r) G (𝓝 (ι r))) (hs : Tendsto s G (𝓝 s₀)) (q : R[X]) :
    Tendsto (fun a => q.eval₂ (ψ a) (s a)) G (𝓝 (q.eval₂ ι s₀)) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval₂_add] using hp.add hq
  | monomial n c => simpa only [eval₂_monomial] using (h c).mul (hs.pow n)

theorem tend_mv {R α σ : Type} [CommRing R] {G : Filter α} {ψ : α → R →+* F} {ι : R →+* F} {s : α → σ → F} {s₀ : σ → F}
    (h : ∀ r, Tendsto (fun a => ψ a r) G (𝓝 (ι r))) (hs : ∀ i, Tendsto (fun a => s a i) G (𝓝 (s₀ i))) (q : MvPolynomial σ R) :
    Tendsto (fun a => q.eval₂ (ψ a) (s a)) G (𝓝 (q.eval₂ ι s₀)) := by
  induction q using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval₂_C] using h c
  | add p q hp hq => simpa only [MvPolynomial.eval₂_add] using hp.add hq
  | mul_X p i hp => simpa only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X] using hp.mul (hs i)

theorem pow_le_prod (s : F) {δ : ℝ} (h0 : 0 ≤ δ) (M : Multiset k) (h : ∀ r ∈ M, δ ≤ ‖s - algebraMap k F r‖) :
    δ ^ M.card ≤ ‖aeval s (M.map fun r => X - C r).prod‖ := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons r M ih =>
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, map_mul, norm_mul, pow_succ']
    refine mul_le_mul ?_ (ih fun x hx => h x (Multiset.mem_cons_of_mem hx)) (pow_nonneg h0 _) (norm_nonneg _)
    simpa using h r (Multiset.mem_cons_self _ _)

theorem near_root [IsAlgClosed k] (s : F) (f : k[X]) : ∃ r : k, f.natDegree ≠ 0 → f.eval r = 0 ∧
    ‖algebraMap k F f.leadingCoeff‖ * ‖s - algebraMap k F r‖ ^ f.natDegree ≤ ‖aeval s f‖ := by
  classical
  by_cases h : f.natDegree = 0
  · exact ⟨0, fun h' => (h' h).elim⟩
  have c : f.roots.card = f.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have ne : f.roots.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty]; intro e; rw [e] at c; exact h c.symm
  obtain ⟨r, hr, hm⟩ := Finset.exists_min_image _ (fun r => ‖s - algebraMap k F r‖) ne
  refine ⟨r, fun _ => ⟨isRoot_of_mem_roots (Multiset.mem_toFinset.1 hr), ?_⟩⟩
  have := pow_le_prod s (norm_nonneg _) f.roots fun x hx => hm x (Multiset.mem_toFinset.2 hx)
  conv_rhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C c, map_mul, norm_mul, aeval_C]
  rw [← c]
  exact mul_le_mul_of_nonneg_left this (norm_nonneg _)

def Appr {R : Type} [CommRing R] [Algebra k R] (ι : R →ₐ[k] F) : Prop :=
  ∃ G : Filter (R →ₐ[k] k), G.NeBot ∧ (∀ r, Tendsto (fun φ => algebraMap k F (φ r)) G (𝓝 (ι r))) ∧ ∀ᶠ φ in G, ∀ r, ι r = 0 → φ r = 0

theorem map_zero_of {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {ι : R →+* A} {φ : R →+* B} (h : ∀ r, ι r = 0 → φ r = 0)
    {q : R[X]} (e : q.map ι = 0) (s : B) : q.eval₂ φ s = 0 := by
  have : q.map φ = 0 := by
    ext n
    rw [coeff_map, h _ (by rw [← coeff_map, e]; rfl)]; rfl
  rw [eval₂_eq_eval_map, this, eval_zero]

theorem Appr.poly [IsAlgClosed k] (hd : DenseRange (algebraMap k F)) {R : Type} [CommRing R] [Algebra k R] (ι : R →ₐ[k] F) (s : F)
    (h : Appr ι) : Appr (aevalTower ι s) := by
  classical
  obtain ⟨G, nb, ht, hk⟩ := h
  have ev : ∀ {A : Type} [CommRing A] [Algebra k A] (φ : R →ₐ[k] A) (x : A) q, aevalTower φ x q = q.eval₂ φ.toRingHom x := fun _ _ _ => rfl
  have key : ∀ {α : Type} (H : Filter α) (φ : α → R →ₐ[k] k) (r : α → k), H.NeBot → Tendsto φ H G →
      Tendsto (fun a => algebraMap k F (r a)) H (𝓝 s) →
      (∀ᶠ a in H, ∀ q : R[X], q.eval₂ ι.toRingHom s = 0 → q.eval₂ (φ a).toRingHom (r a) = 0) → Appr (aevalTower ι s) := by
    intro α H φ r nb h1 h2 h3
    refine ⟨H.map fun a => aevalTower (φ a) (r a), inferInstance, fun q => ?_, h3⟩
    have := tend_poly (ψ := fun a => (algebraMap k F).comp (φ a).toRingHom) (ι := ι.toRingHom) (fun x => (ht x).comp h1) h2 q
    rw [tendsto_map'_iff]
    simpa only [Function.comp_def, ev, hom_eval₂] using this
  by_cases tr : ∃ n, ∃ f : R[X], f.natDegree = n ∧ f.eval₂ ι.toRingHom s = 0 ∧ f.map ι.toRingHom ≠ 0
  swap
  · have : (comap (algebraMap k F) (𝓝 s)).NeBot := comap_neBot fun t ht => hd.mem_nhds ht
    refine key (G ×ˢ comap (algebraMap k F) (𝓝 s)) Prod.fst Prod.snd inferInstance tendsto_fst (tendsto_comap.comp tendsto_snd) ?_
    filter_upwards [tendsto_fst.eventually hk] with a ha q hq
    exact map_zero_of ha (by_contra fun e => tr ⟨_, q, rfl, hq, e⟩) _
  obtain ⟨f, fn, f0, f1⟩ := Nat.find_spec tr
  have mn : ∀ q : R[X], q.natDegree < f.natDegree → q.eval₂ ι.toRingHom s = 0 → q.map ι.toRingHom = 0 := fun q h1 h2 =>
    by_contra fun e => Nat.find_min tr (fn ▸ h1) ⟨q, rfl, h2, e⟩
  have lc : ι f.leadingCoeff ≠ 0 := fun e => by
    have a : f.eraseLead.map ι.toRingHom = f.map ι.toRingHom := by
      conv_rhs => rw [← f.eraseLead_add_monomial_natDegree_leadingCoeff, Polynomial.map_add, map_monomial]
      simp [e]
    rcases f.eraseLead_natDegree_lt_or_eraseLead_eq_zero with l | l
    · exact f1 (a ▸ mn _ l (by rw [eval₂_eq_eval_map, a, ← eval₂_eq_eval_map, f0]))
    · exact f1 (by rw [← a, l, Polynomial.map_zero])
  have d0 : f.natDegree ≠ 0 := fun e => by
    rw [eq_C_of_natDegree_eq_zero e] at f0 lc
    exact lc (by simpa using f0)
  choose r hr using fun φ : R →ₐ[k] k => near_root s (f.map φ.toRingHom)
  have e1 : ∀ᶠ φ in G, φ f.leadingCoeff ≠ 0 := ((ht _).eventually_ne lc).mono fun φ h e => h (by rw [e, map_zero])
  have e2 : ∀ᶠ φ in G, f.eval₂ φ.toRingHom (r φ) = 0 ∧ ‖s - algebraMap k F (r φ)‖ ^ f.natDegree ≤
      ‖f.eval₂ ((algebraMap k F).comp φ.toRingHom) s‖ / ‖algebraMap k F (φ f.leadingCoeff)‖ := by
    filter_upwards [e1] with φ h
    have := hr φ
    rw [natDegree_map_of_leadingCoeff_ne_zero _ h, leadingCoeff_map_of_leadingCoeff_ne_zero _ h, aeval_def, eval₂_map, eval_map] at this
    refine ⟨(this d0).1, ?_⟩
    rw [le_div_iff₀' (norm_pos_iff.2 ((_root_.map_ne_zero _).2 h))]
    exact (this d0).2
  refine key G id r nb tendsto_id ?_ ?_
  · have t := (tend_poly (ψ := fun φ : R →ₐ[k] k => (algebraMap k F).comp φ.toRingHom) (ι := ι.toRingHom) ht
      (tendsto_const_nhds (x := s)) f).norm.div (ht _).norm (norm_ne_zero_iff.2 lc)
    rw [f0, norm_zero, zero_div] at t
    refine Metric.tendsto_nhds.2 fun ε e0 => ?_
    filter_upwards [e2, t.eventually (gt_mem_nhds (pow_pos e0 f.natDegree))] with φ h1 h2
    rw [dist_comm, dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ _ e0.le (h1.2.trans_lt h2)
  · filter_upwards [e1, e2, hk] with φ h1 h2 h3 q
    induction hn : q.natDegree using Nat.strong_induction_on generalizing q with
    | _ n ih =>
      intro hq
      rcases lt_or_ge q.natDegree f.natDegree with l | l
      · exact map_zero_of h3 (mn q l hq) _
      have := ih _ (hn ▸ natDegree_cancelLeads_lt_of_natDegree_le_natDegree l (by omega)) _ rfl
        (by simp only [cancelLeads, eval₂_sub, eval₂_mul, hq, f0, mul_zero, sub_zero])
      simp only [cancelLeads, eval₂_sub, eval₂_mul, id, h2.1, mul_zero, sub_zero, Nat.sub_eq_zero_of_le l, pow_zero, mul_one, eval₂_C] at this
      exact (mul_eq_zero.1 this).resolve_left h1

theorem Appr.surj {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (π : R →ₐ[k] S) (hπ : Function.Surjective π)
    (ι : S →ₐ[k] F) (h : Appr (ι.comp π)) : Appr ι := by
  obtain ⟨G, nb, ht, hk⟩ := h
  refine ⟨G.comap fun φ => φ.comp π, nb.comap_of_range_mem (mem_of_superset hk fun φ h => ?_), fun x => ?_, ?_⟩
  · have hI : ∀ r ∈ RingHom.ker π, φ r = 0 := fun r e => h r (by rw [AlgHom.comp_apply, (RingHom.mem_ker).1 e, map_zero])
    refine ⟨Ideal.Quotient.liftₐ (RingHom.ker π) φ hI |>.comp (Ideal.quotientKerAlgEquivOfSurjective hπ).symm.toAlgHom, ?_⟩
    · ext r
      have : (Ideal.quotientKerAlgEquivOfSurjective hπ).symm (π r) = Ideal.Quotient.mk _ r := by
        rw [AlgEquiv.symm_apply_eq]; rfl
      exact (congrArg (Ideal.Quotient.liftₐ (RingHom.ker π) φ hI) this).trans rfl
  · obtain ⟨r, rfl⟩ := hπ x
    exact (ht r).comp tendsto_comap
  · filter_upwards [tendsto_comap.eventually hk] with φ h x e
    obtain ⟨r, rfl⟩ := hπ x
    exact h r e

theorem appr_mv [IsAlgClosed k] (hd : DenseRange (algebraMap k F)) (n : ℕ) (ι : MvPolynomial (Fin n) k →ₐ[k] F) : Appr ι := by
  induction n with
  | zero =>
    refine Appr.surj (Algebra.ofId k _) (MvPolynomial.C_surjective (Fin 0)) ι ⟨pure (AlgHom.id k k), inferInstance, fun r => ?_, ?_⟩
    · exact tendsto_pure_nhds (fun φ : k →ₐ[k] k => algebraMap k F (φ r)) _ |>.mono_right (le_of_eq (by simp [Algebra.ofId_apply]))
    · simp
  | succ n ih =>
    let e := (MvPolynomial.finSuccEquiv k n).symm
    refine Appr.surj e.toAlgHom e.surjective ι ?_
    have := Appr.poly hd _ (ι (e X)) (ih ((ι.comp e.toAlgHom).comp CAlgHom))
    convert this using 1
    refine Polynomial.algHom_ext' ?_ ?_
    · ext; simp
    · simp

theorem spec [IsAlgClosed k] (hd : DenseRange (algebraMap k F)) (c : Finset F) : ∃ G : Filter (Subring.closure (c : Set F) →+* k), G.NeBot ∧
    (∀ r, Tendsto (fun φ => algebraMap k F (φ r)) G (𝓝 r.1)) ∧ ∀ᶠ φ in G, ∀ r x, r.1 = algebraMap k F x → φ r = x := by
  let R := Algebra.adjoin k (c : Set F)
  have : Algebra.FiniteType k R := (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_adjoin_finset c)
  obtain ⟨n, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 this
  obtain ⟨G, nb, ht, -⟩ := Appr.surj π hπ R.val (appr_mv hd n _)
  have le : Subring.closure (c : Set F) ≤ R.toSubring := Subring.closure_le.2 Algebra.subset_adjoin
  refine ⟨G.map fun φ => φ.toRingHom.comp (Subring.inclusion le), inferInstance, fun r => tendsto_map' ?_, ?_⟩
  · exact (ht ⟨r.1, le r.2⟩).congr fun φ => rfl
  refine eventually_map.2 (.of_forall fun φ r x e => ?_)
  exact (congrArg φ (Subtype.ext e : (⟨r.1, le r.2⟩ : R) = algebraMap k R x)).trans (φ.commutes x)

end MumfordTateTateForms.LG.LevelRing.I
