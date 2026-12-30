import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Kurihara.ArtinLeadingForms
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Crystalline.Kurihara.ArtinLeadingTerm.Norm
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Crys.Root.Zeta
open Fix (Lev)
open Lines (primes)
variable {p : ℕ} [Fact p.Prime] {C A n : Type} [NontriviallyNormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [Fintype n] [DecidableEq n]
  {R : Root p C A} {D D' : Setting p} {Z : R.Zeta D} {Z' : R.Zeta D'} {L : R.Level D} {L' : R.Level D'}

theorem lead_swap [Fam.IsIso D.B] [Fam.IsIso D'.B] (hV : Z.V.Laws) (hV' : Z'.V.Laws) (st : R.IsStep D D') (E : L.geo.Step L'.geo) {χ}
    (fine : E.Fine χ) {x y : Multivectors.Position (Z.δ L χ)} {x' y' : Multivectors.Position (Z'.δ L' (χ.comp E.φ))}
    (h : ∀ S : Lev D.K, E.T₁ ⊆ S.S → (∀ t, (Z.V.Θ Z.X 1 S.S t).Primitive) → ∀ ψ : Chars (Cl D.K.toSubgroup S.S) C,
      (∀ (v : D.B.PrimesAboveP D.K) s, ψ (toCl _ _ (D.B.loc D.K v.emb s)) = χ (L.tor (D.B.loc D.K v.emb s))) →
      Z'.Z.z S.S (ψ.comp (Cl.map E.le (subset_refl S.S))) _ x' * Z.Z.z S.S ψ _ y =
        Z'.Z.z S.S (ψ.comp (Cl.map E.le (subset_refl S.S))) _ y' * Z.Z.z S.S ψ _ x)
    {Q : n → Marked p} (hQ : L.geo.AreLines Q) (hQ' : L'.geo.AreLines (E.above Q)) {d e d' e'} (hd : Z.IsLead L Q χ x d)
    (he : Z.IsLead L Q χ y e) (hd' : Z'.IsLead L' (E.above Q) (χ.comp E.φ) x' d') (he' : Z'.IsLead L' (E.above Q) (χ.comp E.φ) y' e')
    (t : n → A) :
    (∑ J, d' J * ∏ i ∈ J, t i.1) * ∑ J, e J * ∏ i ∈ J, t i = (∑ J, e' J * ∏ i ∈ J, t i.1) * ∑ J, d J * ∏ i ∈ J, t i := by
  suffices k : ∀ t : n → ℕ, (∑ J, d' J * ∏ i ∈ J, (t i.1 : A)) * ∑ J, e J * ∏ i ∈ J, (t i : A) =
      (∑ J, e' J * ∏ i ∈ J, (t i.1 : A)) * ∑ J, d J * ∏ i ∈ J, (t i : A) by
    let P (a : Finset (n × Fin p) → A) (b : Finset n → A) : MvPolynomial n A := (∑ J, .C (a J) * ∏ i ∈ J, .X i.1) * ∑ J, .C (b J) * ∏ i ∈ J, .X i
    simpa [P, sub_eq_zero] using congrArg (MvPolynomial.eval t) (ArtinLeadingForms.poly_zero (PadicAlgCl p) (P d' e - P e' d) fun t => by simp [P, k t])
  clear t; intro t
  have le : D'.K.toSubgroup ≤ D.K.toSubgroup := E.le
  have pQ := Lines.isPrimeSet_primes D.K Q
  obtain ⟨S, sS, prim⟩ := Z.prim ⟨_, E.level.union pQ⟩
  obtain ⟨s1, s2⟩ := Set.union_subset_iff.1 sS
  have s0 : L.T ⊆ S.S := E.sub.trans (E.sub₁.trans s1)
  obtain ⟨Y, pY, onto, aux⟩ := ArtinLeadingForms.exists_aux L s0 fine.gen.1
  obtain ⟨T, eT⟩ : ∃ T : Lev D.K, T.S = L.T ∪ primes D.K Q ∪ Y := ⟨⟨_, (L.level.union pQ).union pY⟩, rfl⟩
  obtain ⟨T', eT'⟩ : ∃ T' : Lev D'.K, T'.S = T.S ∪ L'.T := ⟨⟨_, (T.level.mono le).union L'.level.1⟩, rfl⟩
  obtain ⟨U, eU⟩ : ∃ U : Lev D.K, U.S = S.S ∪ Y := ⟨⟨_, S.level.union pY⟩, rfl⟩
  obtain ⟨TT, LT⟩ := Set.union_subset_iff.1 eT'.ge
  have YT := (Set.union_subset_iff.1 eT.ge).2
  have SU := (Set.union_subset_iff.1 eU.ge).1
  have TU : T.S ⊆ U.S := fun w m => eU.ge ((eT.le m).imp_left (Set.union_subset s0 s2 ·))
  have cov := ArtinLeadingForms.covers Z L hQ eT fun w m => (aux w m).1
  have cov' : L'.Covers (E.above Q) T' := ⟨LT, ⟨⟨T'.level, L'.modulus.R_subset.trans LT⟩,
    fun w m n => (eT'.le m).elim (fun m => ArtinLeadingForms.good_up E st.c (cov.good.good w m n)) (L'.modulus.good w · n),
    fun w m n => (eT'.le m).elim (fun m => (cov.good.deep w m n).mono le) (L'.modulus.deep w · n)⟩,
    fun i => TT (T.level.stable _ (pow_mem (L.geo.dec _ E.σ).2 _) _ (cov.mem i.1))⟩
  have u := ArtinLeadingForms.eul_unit Z L hQ cov.good (χ := χ) fun w m φ f => by
    simpa only [pow_one] using ((aux w ((eT.le m.1).resolve_left m.2)).2 φ f).2 1 one_pos
  have u' := ArtinLeadingForms.eul_unit Z' L' hQ' cov'.good (χ := χ.comp E.φ) fun w m φ f => by
    have o : w ∉ L.T ∪ primes D.K Q := fun k => m.2 (k.imp (E.sub ·) (ArtinLeadingForms.primes_above E ·))
    obtain ⟨a, fa, N, pos, k⟩ := ArtinLeadingForms.frob_up _ (ArtinLeadingForms.W_unr L χ (o ∘ .inl)) le ⟨φ, le φ.2⟩ f
    rw [show ArtinLeadingForms.W L' (χ.comp E.φ) φ = _ from (congrArg₂ (fun g M => (χ g : C) • M) (E.φ_tor φ) (E.ρ_eq φ)).trans k]
    exact ((aux w ((eT.le ((eT'.le m.1).resolve_right (m.2 ∘ .inl))).resolve_left o)).2 a fa).2 N pos
  obtain ⟨l, l1, l2, l3⟩ := ArtinLeadingForms.exists_dir (U := KuriharaTheta.lev L) onto YT hQ.toIsNew
    (fun i => s2 (Set.mem_iUnion_of_mem i (Place.mem_prime_self _ _))) cov.mem (Sum.elim (t ·) fun _ => -1)
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr] at l2
  obtain ⟨l', el⟩ : ∃ l' : Torus D'.K.toSubgroup T'.S →ₜ* Multiplicative ℤ_[p], ∀ g, l' (toTorus _ _ g) = l (toTorus _ _ ⟨g, le g.2⟩) :=
    ⟨l.comp (Torus.map (Cl.map le TT)), fun g => congrArg l (Fix.torus_map le TT g)⟩
  have tame : IsTame l := fun v s => l1 _ (D.B.place_mem v.emb) _ (D.B.mem_D.2 ⟨_, rfl⟩)
  have tame' : IsTame l' := fun v s => (el _).trans (l1 _ (D'.B.place_mem v.emb) _ (D'.B.mem_D.2 ⟨_, rfl⟩))
  have cj (a : D.GK) {g g'} (m : g ∈ D.K.toSubgroup) (m' : g' ∈ D'.K.toSubgroup) (e : g' = a * g * a.1⁻¹) :
      l' (toTorus _ _ (Lines.inK _ g')) = l (toTorus _ _ (Lines.inK _ g)) := by
    rw [Lines.inK_of_mem m, Lines.inK_of_mem m', el, show ⟨g', le m'⟩ = a * ⟨g, m⟩ * a⁻¹ from Subtype.ext e, map_mul, map_mul (toTorus _ _),
      map_inv, mul_inv_cancel_comm]
  have c1 (i : n × Fin p) := cj (L.geo.dec _ E.σ ^ i.2.1) (hQ.deep i.1).isTau.1.2 (hQ'.deep i).isTau.1.2 rfl
  have c2 (i : n × Fin p) := cj (L.geo.dec _ E.σ ^ i.2.1) (hQ.deep i.1).isFrob.1 (hQ'.deep i).isFrob.1 rfl
  have l3 (w) (m : w ∈ U.S \ T.S) := l3 w ⟨(eU.le m.1).resolve_right (m.2 <| YT ·), m.2⟩
  have key := Crys.Lead.unique (Filter.Tendsto.congr' ?_ ((hd' T' cov' l' tame').mul (he T cov l tame)))
    ((he' T' cov' l' tame').mul (hd T cov l tame))
  · simp only [dirMono, Expansion.mono, c1, c2, l2, neg_neg, Finset.prod_const_one, mul_one, ← Nat.cast_prod, PadicInt.coe_natCast,
      map_natCast, Nat.cast_smul_eq_nsmul, nsmul_eq_mul'] at key ⊢
    exact (u'.mul u).mul_left_cancel (by rw [mul_mul_mul_comm, key, mul_mul_mul_comm])
  filter_upwards [ArtinLeadingForms.z_up Z L hV cov.sub TU tame (fun v i => (L.site.gen_subset_off fine.gen).2 (v, _)) l3,
    ArtinLeadingForms.z_up Z' L' hV' (S := U.up le) LT (eT'.le.trans (Set.union_subset TU (E.sub₁.trans (s1.trans SU)))) tame'
      (fun v i => (L'.site.gen_subset_off fine.gen').2 (v, _)) fun w m φ f z => by
        have o : w ∉ T.S := (m.2 <| TT ·)
        obtain ⟨a, fa, N, pos, k⟩ := ArtinLeadingForms.frob_up (l.comp (toTorus _ _)).toMonoidHom (fun g i => by simp [toTorus, toCl_inertia o i]) le ⟨φ, le φ.2⟩ f
        exact l3 w ⟨m.1, o⟩ a fa ((pow_eq_one_iff_left pos.ne').1 (k.symm.trans ((el φ).symm.trans z)))] with ξ k k'
  obtain ⟨ψ, eψ⟩ : ∃ ψ : Chars (Cl D.K.toSubgroup U.S) C, ∀ g, ψ (toCl _ _ g) = χ (L.tor g) * ξ (l (toTorus _ _ g)) :=
    ⟨((χ.comp (L.proj T) * ξ.comp l).comp (Torus.ofCl _ _)).comp (Cl.map le_rfl TU), fun g => by rw [ArtinLeadingForms.cl_map, ← KuriharaTheta.proj_apply L cov.sub]; rfl⟩
  obtain ⟨a, ha, k⟩ := k ψ eψ
  obtain ⟨b, hb, k'⟩ := k' (ψ.comp (Cl.map E.le (subset_refl U.S))) fun g =>
    ((ArtinLeadingForms.cl_map ..).trans (eψ ⟨g, le g.2⟩)).trans (congrArg₂ (χ · * ξ ·) (E.φ_tor g) (el g)).symm
  have := h U (s1.trans SU) (fun t => ArtinLeadingForms.prim_up Z hV ((KuriharaTheta.pR_subset_level L).trans s0) SU
    (fun w m φ f => ((aux w ((eU.le m.1).resolve_left m.2)).2 φ f).1) (prim t)) ψ fun v s => by rw [eψ, tame, map_one, mul_one]
  rw [k, k, k', k', mul_mul_mul_comm, eq_comm, mul_mul_mul_comm, eq_comm] at this
  exact congrArg _ ((hb.mul ha).mul_left_cancel this)

end ArtinSoluble.L.Crys.Root.Zeta
