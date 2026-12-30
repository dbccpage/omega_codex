import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part24.Lemmas.Part03

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N Module IntermediateField Filter Topology Function
open MulAut (conjNormal)
variable {p : ℕ} [hp : Fact p.Prime]
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 800000 in
theorem quotientCurves_holds : QuotientCurves := by
  rintro p hp Ω Γ H _ _ _ _ _ _ _ _ Δ _ ϖ η - cΔ ϖ1 ⟨F, _, _, _, r, C, ε, d, T, ⟨σ, a, ρ, m1, m2, m3, m4, m5, m6⟩, inj⟩
  classical
  have a1 : ∀ i, ∀ z ∈ C i, a 1 i z = z := fun i z o => by simpa using (((m1 i).2 z o).2 1 1).symm
  have ac : ∀ (e : Γ) i c, a e i (algebraMap Ω F c) = algebraMap Ω F (ϖ e c) := fun e i => ((m2 e).1 i).1
  have ad : ∀ e ∈ Δ, ∀ i c, a e i (algebraMap Ω F c) = algebraMap Ω F c := fun e o i c => by rw [ac, (QuotientGroup.eq_one_iff e).2 o, ϖ1]; rfl
  have cc : ∀ {e i j}, σ e i = j → ∀ e', ∀ z ∈ C i, a (e' * e) i z = a e' j (a e i z) := by rintro e i _ rfl e' z o; exact ((m1 i).2 z o).2 e e'
  have cm : ∀ {e i j}, σ e i = j → ∀ z, a e i z ∈ C j ↔ z ∈ C i := by rintro e i _ rfl; exact ((m2 e).1 i).2.1
  have sy : ∀ {e i j}, σ e i = j → ∀ l : CurveHomProduct p C, CarriesFunctionTo (a e i) (l i).1 (ρ e l j).1 := by rintro e i _ rfl; exact ((m2 e).1 i).2.2
  choose s hs using fun (e : Γ) i => show ∃ s : ConstantPreservingAutomorphisms Ω F, s.1.1 = a e i from ⟨⟨(a e i, .ofBijective (RingHom.mk' ⟨⟨ϖ e, (algebraMap Ω F).injective (by simp only [← ac e i, map_one])⟩, fun x y => (algebraMap Ω F).injective (by simp only [← ac e i, map_mul])⟩
    fun x y => (algebraMap Ω F).injective (show algebraMap Ω F (ϖ e _) = algebraMap Ω F (ϖ e x + ϖ e y) by simp only [← ac e i, map_add])) ⟨RingHom.injective _, fun c => ⟨ϖ (e⁻¹ : Γ) c, (algebraMap Ω F).injective ((ac e _ _).symm.trans (by
      rw [← ac _ i, ← cc rfl e _ ((C i).algebraMap_mem c), mul_inv_cancel, a1 i _ ((C i).algebraMap_mem c)]))⟩⟩), ac e i⟩, rfl⟩
  let S := fun i : Fin r => Δ ⊓ (MulAction.stabilizer _ i).comap σ
  choose D hD using fun i => show ∃ D : IntermediateField Ω F, ∀ z, z ∈ D ↔ z ∈ C i ∧ ∀ e : S i, a e i z = z from ⟨((C i).toSubfield ⊓ ⨅ e : S i, RingHom.eqLocusField (a e i).toRingHom (.id F)).toIntermediateField
    fun c => ⟨(C i).algebraMap_mem c, Subfield.mem_iInf.2 fun e => ad _ e.2.1 i c⟩, fun z => and_congr_right fun _ => Subfield.mem_iInf⟩
  have le : ∀ i, D i ≤ C i := fun i z o => ((hD i z).1 o).1
  have fx := fun i => have : CompactSpace (S i) := isCompact_iff_compactSpace.1 (cΔ.inter (Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_of_mem_nhds _ (mem_of_superset (((m1 i).2 0 (zero_mem _)).1.mem_nhds (x := 1) (by simp)) fun _ => And.left)))).isCompact
    curve_fixedField_and_galois_action (m1 i).1 (fun e : S i => a e i) (fun e => cm e.2.2) (fun z o => ⟨by
      convert ((m1 i).2 z o).1.preimage (continuous_subtype_val (p := (· ∈ S i))) using 1
      exact Set.ext fun e => (and_iff_right e.2.2).symm, fun e e' => cc e.2.2 _ z o⟩) (hD i)
  have ag : ∀ {e e' : Γ} {i}, (e : Γ ⧸ Δ) = e' → σ e i = σ e' i → ∀ z ∈ D i, a e' i z = a e i z := fun {e e' i} u v z o => by
    have w : σ (e⁻¹ * e') i = i := by simp [← v]
    rw [← mul_inv_cancel_left e e', cc w e z (le i o), ((hD i z).1 o).2 ⟨_, QuotientGroup.eq.1 u, w⟩]
  have d1 : ∀ {e i j}, σ e i = j → ∀ z ∈ D i, a e i z ∈ D j := fun {e i j} u z o => (hD _ _).2 ⟨(cm u z).2 (le i o), fun δ => (cc u _ z (le i o)).symm.trans
    (ag (by rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 δ.2.1, one_mul]) (by rw [map_mul, Equiv.Perm.mul_apply, u]; exact δ.2.2.symm) z o)⟩
  obtain ⟨n, o, ι, oι, ho⟩ : ∃ (n : ℕ) (o : Fin r → Fin n) (ι : Fin n → Fin r), (∀ k, o (ι k) = k) ∧ ∀ i j, o i = o j ↔ ∃ e ∈ Δ, σ e i = j := by
    let q : Setoid (Fin r) := ⟨fun i j => ∃ e ∈ Δ, σ e i = j, fun i => ⟨1, one_mem _, by simp⟩, fun ⟨e, u, v⟩ => ⟨e⁻¹, inv_mem u, by simp [← v]⟩, fun ⟨e, u, v⟩ ⟨e', u', v'⟩ => ⟨e' * e, mul_mem u' u, by simp [v, v']⟩⟩
    exact ⟨_, fun i => Finite.equivFin (Quotient q) ⟦i⟧, fun k => ((Finite.equivFin (Quotient q)).symm k).out, by simp, fun i j => (Equiv.apply_eq_iff_eq _).trans Quotient.eq⟩
  have oo : ∀ {e e' : Γ} {i j}, (e : Γ ⧸ Δ) = e' → o i = o j → o (σ e i) = o (σ e' j) := fun {e e' i j} u v => ((ho i j).1 v).elim fun x w =>
    (ho _ _).2 ⟨e' * x * e⁻¹, (QuotientGroup.eq_one_iff _).1 (by simp [u, (QuotientGroup.eq_one_iff x).2 w.1]), by simp [w.2]⟩
  obtain ⟨σ', hσ⟩ : ∃ σ' : Γ ⧸ Δ →* Equiv.Perm (Fin n), ∀ (e : Γ) i, σ' e (o i) = o (σ e i) := ⟨MonoidHom.toHomPerm (⟨⟨fun γ k => o (σ γ.out (ι k)), funext fun k => (oo (e' := 1) (QuotientGroup.out_eq' _) rfl).trans (by rw [map_one]; exact oι k)⟩,
    fun x y => funext fun k => (oo (e' := x.out * y.out) (by simp) rfl).trans (by rw [map_mul]; exact oo rfl (oι _).symm)⟩ : _ →* Function.End (Fin n)), fun e i => oo (QuotientGroup.out_eq' _) (oι _)⟩
  choose L l1 l2 using fun (γ : Γ ⧸ Δ) k => show ∃ e : Γ, e = γ ∧ σ e (ι k) = ι (σ' γ k) from ((ho (σ γ.out (ι k)) (ι (σ' γ k))).1 (by rw [← hσ, oι, oι, QuotientGroup.out_eq'])).elim fun x w =>
    ⟨x * γ.out, by simp [(QuotientGroup.eq_one_iff x).2 w.1], by simpa using w.2⟩
  have a3 : ∀ γ k z, a (L γ k) (ι k) z ∈ D (ι (σ' γ k)) ↔ z ∈ D (ι k) := fun γ k z => ⟨fun u => by
    have v := (cm (l2 γ k) z).1 (le _ u)
    have := d1 (e := (L γ k)⁻¹) (j := ι k) (by simp [← l2]) _ u
    rwa [← cc (l2 γ k) _ z v, inv_mul_cancel, a1 _ z v] at this, d1 (l2 γ k) z⟩
  have a4 : ∀ γ γ' k, ∀ z ∈ D (ι k), a (L (γ' * γ) k) (ι k) z = a (L γ' (σ' γ k)) (ι (σ' γ k)) (a (L γ k) (ι k) z) := fun γ γ' k z u =>
    (ag (by simp [l1]) (by simp [l2]) z u).trans (cc (l2 γ k) _ z (le _ u))
  obtain ⟨ρ', hρ⟩ := in_rho (p := p) (C := fun k => D (ι k)) (fun k => (fx _).1) σ' (fun γ k => s (L γ k) (ι k)) (by simpa only [hs] using a3) (by simpa only [hs] using a4)
  simp only [hs] at hρ
  choose δ δ1 δ2 using fun i => (ho _ i).1 (oι (o i))
  choose R τ τ1 τ2 _ τ3 using fun i => in_mv (p := p) (fx (ι (o i))).1 (m1 i).1 (s (δ i) (ι (o i))) fun z u => hs _ _ ▸ (cm (δ2 i) z).2 (le _ u)
  simp only [hs] at τ2 τ3
  obtain ⟨P, hP⟩ : ∃ P : CurveHomProduct p (fun k => D (ι k)) →ₗ[ℂ_[p]] CurveHomProduct p C, ∀ l i, P l i = τ i (l (o i)) := ⟨.pi fun i => τ i ∘ₗ .proj (o i), fun _ _ => rfl⟩
  have gv : ∀ {X Y : IntermediateField Ω F} {b c : RingAut F} {l : CompleteCurveHomSpan p X} {l' : Ge Y → ℂ_[p]}, (∀ z ∈ X, c z = b z) → CarriesFunctionTo b l.1 l' → CarriesFunctionTo c l.1 l' := fun u v =>
    in_cmp (a := 1) (fun _ => id) u (fun x y w => congrArg _ (Subtype.ext (AlgEquiv.ext w))) v
  have p1 : ∀ e ∈ Δ, ∀ k i, σ e (ι k) = i → ∀ l, CarriesFunctionTo (a e (ι k)) (l k).1 (P l i).1 := fun e u k i v l => by
    obtain rfl : o i = k := ((ho _ i).2 ⟨e, u, v⟩).symm.trans (oι k)
    rw [hP]
    exact gv (ag (QuotientGroup.eq.2 (mul_mem (inv_mem (δ1 i)) u)) ((δ2 i).trans v.symm)) (τ3 i _)
  have pe : ∀ (e : Γ) l, P (ρ' e l) = ρ e (P l) := fun e l => funext ((σ e).surjective.forall.2 fun i => Subtype.ext (by
    have w : σ (δ (σ e i)) (ι (σ' e (o i))) = σ e i := by rw [hσ, δ2]
    refine transport_unique (a := a e i * a (δ i) (ι (o i))) (fun z u => (cm rfl _).2 ((cm (δ2 i) z).2 (le _ u))) (gv (fun z u => ?_) (transport_forms_mul (fun z u => (cm w z).2 (le _ u)) (hρ e l (o i)) (p1 _ (δ1 _) _ _ w _)))
      (transport_forms_mul (fun z => (cm rfl z).2) (p1 _ (δ1 i) _ i (δ2 i) l) (sy rfl _))
    exact (cc (δ2 i) e z (le _ u)).symm.trans ((ag (by simp [l1, (QuotientGroup.eq_one_iff _).2 (δ1 _)]) (by simp [l2, w, δ2]) z u).trans (cc (l2 _ _) _ z (le _ u)))))
  choose t t1 t2 t3 using fun k => mul_eq_finsum_conjNormal_of_subgroup (p := p) (m1 (ι k)).1 (fx _).1 (le _) fun g z u => ((fx _).2 g).elim fun e w => w z u ▸ (cm e.2.2 z).2 u
  obtain ⟨Q, hQ⟩ : ∃ Q : CurveHomProduct p C →ₗ[ℂ_[p]] CurveHomProduct p (fun k => D (ι k)), ∀ l k, Q l k = t k (l (ι k)) := ⟨.pi fun k => t k ∘ₗ .proj (ι k), fun _ _ => rfl⟩
  have pi : Injective P := LeftInverse.injective (g := Q) fun l => funext fun k => (hQ _ k).trans (t1 k _ _ (gv (c := 1) (fun z u => (a1 _ z (le _ u)).symm) (p1 1 (one_mem _) k _ (by simp) l)))
  have pq : ∀ v ∈ ε.range, P (Q v) = v := fun v u => by
    have w : ∀ e ∈ Δ, ρ e v = v := fun e x => (m6.trans_le (iSup₂_le (a := LinearMap.eqLocus (ρ e) .id) fun B b => by
      rintro _ ⟨y, rfl⟩
      exact (LinearMap.congr_fun ((m2 e).2.2 B b) y).symm.trans (congrArg B (by simp [(QuotientGroup.eq_one_iff e).2 x])))) u
    refine funext fun i => Subtype.ext (transport_unique (fun z u => (cm (δ2 i) z).2 (le _ u)) (p1 _ (δ1 i) _ i (δ2 i) _) ?_)
    rw [hQ]
    exact transport_forms_mul (a := 1) (fun z => (cm (δ2 i) z).2) (t2 _ _ fun g => ((fx _).2 g).elim fun e x => gv (c := g.1.toRingEquiv) x (by simpa only [w _ e.2.1] using sy e.2.2 v)) (by simpa only [w _ (δ1 i)] using sy (δ2 i) v)
  have tr : ∀ i x, T i x ∈ ε.range := fun i x => m6.ge (le_iSup₂ (f := fun B (_ : B ∈ Set.range T) => B.range) _ ⟨i, rfl⟩ ⟨x, rfl⟩)
  have ee : ∀ v ∈ ε.range, ε v = v := by rintro _ ⟨v, rfl⟩; exact LinearMap.congr_fun m4 v
  have q1 : ∀ v, P (Q (ε v)) = ε v := fun v => pq _ ⟨v, rfl⟩
  have q2 : ∀ i x, P (Q (T i x)) = T i x := fun i x => pq _ (tr i x)
  refine ⟨F, _, _, ‹_›, n, fun k => D (ι k), Q ∘ₗ ε ∘ₗ P, d, fun i => Q ∘ₗ T i, ⟨σ', fun γ k => a (L γ k) (ι k), ρ', fun k => ⟨(fx _).1, fun z u => ⟨?_, fun γ γ' => a4 γ γ' k z u⟩⟩,
    QuotientGroup.mk_surjective.forall.2 fun e => ⟨fun k => ⟨fun c => by rw [ac, l1], a3 _ k, fun l => hρ _ l k⟩, LinearMap.ext fun l => pi ?_, Set.forall_mem_range.2 fun i => LinearMap.ext fun x => pi ?_⟩, ?_,
    LinearMap.ext fun l => congrArg Q ((congrArg ε (q1 _)).trans (ee _ ⟨_, rfl⟩)), fun w => m5 (LinearMap.ext fun v => ?_), le_antisymm ?_ (iSup₂_le ?_)⟩, fun v w u => inj ?_⟩
  · let U : Subgroup (Γ ⧸ Δ) := ⟨⟨⟨{γ | σ' γ k = k ∧ a (L γ k) (ι k) z = z}, fun {x y} v w => ⟨by simp [v.1, w.1], by rw [a4 _ _ k z u, w.1, w.2, v.2]⟩⟩, by simp, (ag (l1 1 k).symm (by simp [l2]) z u).trans (a1 _ z (le _ u))⟩, fun {x} v =>
      ⟨by simpa [Equiv.symm_apply_eq] using v.1.symm, by simpa only [v.1, v.2, inv_mul_cancel] using (a4 x x⁻¹ k z u).symm.trans ((ag (e := 1) (by simp [l1]) (by simp [l2]) z u).trans (a1 _ z (le _ u)))⟩⟩
    refine U.isOpen_of_mem_nhds (mem_of_superset (QuotientGroup.isOpenMap_coe.image_mem_nhds (((m1 (ι k)).2 z (le _ u)).1.mem_nhds (x := 1) ⟨by simp, a1 _ z (le _ u)⟩)) ?_)
    rintro _ ⟨e, v, rfl⟩
    have w : σ' e k = k := by rw [← oι k, hσ, v.1]
    exact ⟨w, (ag (l1 _ k).symm (by rw [l2, w, v.1]) z u).trans v.2⟩
  · exact (q1 _).trans ((congrArg ε (pe e l)).trans ((LinearMap.congr_fun (m2 e).2.1 _).trans ((congrArg (ρ e) (q1 _).symm).trans (pe e _).symm)))
  · exact (q2 i _).trans ((LinearMap.congr_fun ((m2 e).2.2 _ ⟨i, rfl⟩) x).trans ((congrArg (ρ e) (q2 i x).symm).trans (pe e _).symm))
  · refine Submodule.span_induction (p := fun B _ => Q ∘ₗ B ∘ₗ P ∈ _) ?_ (by simp) (fun x y _ _ u v => by rw [LinearMap.add_comp, LinearMap.comp_add]; exact add_mem u v)
      (fun c x _ u => (congrArg (· ∈ _) (LinearMap.ext fun l => (Q.map_smul c.1 (x (P l))).symm)).mp (Submodule.smul_mem _ c u)) m3
    rintro B ⟨i, j, α, N, f, hf, hB⟩
    have z : ∀ l k, ι k ≠ j → Q (B (P l)) k = 0 := fun l k u => by rw [hQ, (hB _).1 _ u, map_zero]
    rcases em' (∃ k, ι k = j) with u | ⟨k, rfl⟩
    · rw [show Q ∘ₗ B ∘ₗ P = 0 from LinearMap.ext fun l => funext fun k => z l k fun v => u ⟨k, v⟩]; exact zero_mem _
    obtain ⟨N', κ, m, m0, k1, k2⟩ := t3 k N
    refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := (⊥ : Subfield ℂ_[p])).2 m0)).1 (Submodule.subset_span ⟨o i, k, .ofRingEquiv (f := α.toRingEquiv.trans (a (δ i) (ι (o i))).symm) fun c =>
      (a _ _).symm_apply_eq.2 ((α.commutes c).trans (ad _ (δ1 i) _ c).symm), N', fun u => R i (f (κ u)), fun u y => (a _ _).eq_symm_apply.2 ((τ2 i _ _).trans ((congrArg _ ((a _ _).apply_symm_apply _)).trans ((hf _ y).trans (congrArg α (k1 u y))))),
      fun l => ⟨fun k' u => smul_eq_zero_of_right (m : ℂ_[p]) (z l k' fun v => u (LeftInverse.injective oι v)), fun u => ?_⟩⟩)
    refine Eq.trans (congrArg (fun x : CompleteCurveHomSpan p (D (ι k)) => m * x.1 u) (hQ _ k)) ((k2 _ (fun u => (P l i).1 (f u)) (fun x y => (congrArg _ (eq_mul_inv_of_mul_eq (Subtype.ext (AlgEquiv.ext (α.surjective.forall.2 fun c => ?_))))).trans
      (hc_apply_conj (mem_hc_of_mem_span (P l i)) (f x) (f y))) (hB _).2 u).trans (finsum_congr fun x => by rw [hP, τ1]; rfl))
    exact (congrArg _ (hf x c)).trans ((hf _ _).trans (Eq.trans (congrArg (fun w => α (x.1.1 (y.1.1 w))) (x.1.1.symm_apply_apply c)) ((congrArg _ (hf y c)).trans (hf x _)).symm))
  · exact (ee _ ⟨v, rfl⟩).symm.trans ((congrArg ε (q1 v).symm).trans ((q1 _).symm.trans ((congrArg P (LinearMap.congr_fun w _)).trans (map_zero P))))
  · rintro _ ⟨l, rfl⟩
    exact (m6.trans_le (iSup₂_le (a := Submodule.comap Q (⨆ B ∈ Set.range fun i => Q ∘ₗ T i, B.range)) (Set.forall_mem_range.2 fun i => by
      rintro _ ⟨x, rfl⟩; exact le_iSup₂ (f := fun B (_ : B ∈ Set.range fun i => Q ∘ₗ T i) => B.range) _ ⟨i, rfl⟩ ⟨x, rfl⟩))) ⟨P l, rfl⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨x, rfl⟩
    exact ⟨Q (T i x), congrArg Q ((congrArg ε (q2 i x)).trans (ee _ (tr i x)))⟩
  simpa only [map_sum, LinearMap.comp_apply, q2] using congrArg P u
end ProPGrothendieck.MotivicMarkedExtensions
