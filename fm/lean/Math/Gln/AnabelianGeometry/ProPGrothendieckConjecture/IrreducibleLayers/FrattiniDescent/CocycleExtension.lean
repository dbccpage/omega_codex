import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.TraceDeterminantStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.FoxCalculus

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries Filter Topology
open scoped MvPowerSeries.WithPiTopology
theorem f3_mat {V R : Type} [Group V] [CommRing R] (ψ χ : V →* R) {v c b : V → R} (hc : ∀ s t, c (s * t) = c s + ψ s * c t) (hv : ∀ s t, v (s * t) = v s + χ s * v t)
    (hb : ∀ s t, b (s * t) = b s + χ s * ψ s * b t + v s * ψ s * c t) : ∃ φ : V →* GL (Fin 3) R, ∀ s, (φ s).1 = !![χ s * ψ s, v s * ψ s, b s; 0, ψ s, c s; 0, 0, 1] := by
  have b1 : b 1 = 0 := by simpa [twistedCocycle_one hv] using hb 1 1
  let φ : V →* Matrix (Fin 3) (Fin 3) R :=
    { toFun s := !![χ s * ψ s, v s * ψ s, b s; 0, ψ s, c s; 0, 0, 1]
      map_one' := by rw [Matrix.one_fin_three]; simp [b1, twistedCocycle_one hv, twistedCocycle_one hc]
      map_mul' s t := by
        rw [Matrix.mul_fin_three, hc, hv, hb, map_mul, map_mul]
        ext i j
        fin_cases i <;> fin_cases j <;> simp <;> ring }
  exact ⟨φ.toHomUnits, fun _ => rfl⟩
section
variable {V R : Type} [Group V] [CommRing R] {ψ : V →* R} {A : AddSubgroup R} {z : V → V → A}
  (hA : (∀ v, ∀ a ∈ A, ψ v * a ∈ A) ∧ (∀ a, z 1 a = 0) ∧ ∀ a b c, (z a b).1 + z (a * b) c = ψ a * z b c + z a (b * c))
def cocycleExtensionType (_ : (∀ v, ∀ a ∈ A, ψ v * a ∈ A) ∧ (∀ a, z 1 a = 0) ∧ ∀ a b c, (z a b).1 + z (a * b) c = ψ a * z b c + z a (b * c)) : Type := A × V
instance f3M : Mul (cocycleExtensionType hA) := ⟨fun a b => (a.1 + ⟨_, hA.1 a.2 _ b.1.2⟩ + z a.2 b.2, a.2 * b.2)⟩
instance f3O : One (cocycleExtensionType hA) := ⟨(0, 1)⟩
instance f3I : Inv (cocycleExtensionType hA) := ⟨fun a => (-(⟨_, hA.1 a.2⁻¹ _ a.1.2⟩ + z a.2⁻¹ a.2), a.2⁻¹)⟩
instance f3G : Group (cocycleExtensionType hA) := Group.ofLeftAxioms
  (fun a b c => Prod.ext (Subtype.ext (show a.1.1 + ψ a.2 * b.1.1 + z a.2 b.2 + ψ (a.2 * b.2) * c.1.1 + z (a.2 * b.2) c.2 = a.1.1 + ψ a.2 * (b.1.1 + ψ b.2 * c.1.1 + z b.2 c.2) + z a.2 (b.2 * c.2) by
    rw [map_mul]; linear_combination hA.2.2 a.2 b.2 c.2)) (mul_assoc a.2 b.2 c.2))
  (fun a => Prod.ext (Subtype.ext (show 0 + ψ 1 * a.1.1 + z 1 a.2 = a.1.1 by simp [hA.2.1])) (one_mul a.2))
  fun a => Prod.ext ((add_assoc _ _ _).trans (neg_add_cancel _)) (inv_mul_cancel a.2)
variable [TopologicalSpace V] [TopologicalSpace R]
instance f3T : TopologicalSpace (cocycleExtensionType hA) := inferInstanceAs (TopologicalSpace (A × V))
variable [IsTopologicalRing R] [IsTopologicalGroup V] [CompactSpace V] [TotallyDisconnectedSpace V] [CompactSpace A] [TotallyDisconnectedSpace A]
theorem f3_ex {p g : ℕ} [Fact p.Prime] (cψ : Continuous ψ) (cz : Continuous fun u : V × V => z u.1 u.2) (hp : Tendsto (fun n => (p : R) ^ n) atTop (𝓝 0)) (hV : ProP p V) {x : Fin g ⊕ Fin g → V}
    (hs : IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr)) (w : Fin g ⊕ Fin g → cocycleExtensionType hA) (hx : ∀ i, (w i).2 = x i) (hw : (rel (w ∘ .inl) (w ∘ .inr)).1 = 0) :
    ∃ b : V → R, Continuous b ∧ (∀ s t, b (s * t) = b s + ψ s * b t + z s t) ∧ b ∘ x = fun i => (w i).1.1 := by
  have c1 : Continuous fun a : cocycleExtensionType hA => a.1 := continuous_fst
  have c2 : Continuous fun a : cocycleExtensionType hA => a.2 := continuous_snd
  have : IsTopologicalGroup (cocycleExtensionType hA) :=
    { continuous_mul := (((c1.comp continuous_fst).add (((cψ.comp (c2.comp continuous_fst)).mul (continuous_subtype_val.comp (c1.comp continuous_snd))).subtype_mk _)).add
        (cz.comp ((c2.comp continuous_fst).prodMk (c2.comp continuous_snd)))).prodMk ((c2.comp continuous_fst).mul (c2.comp continuous_snd))
      continuous_inv := ((((cψ.comp c2.inv).mul (continuous_subtype_val.comp c1)).subtype_mk _).add (cz.comp (c2.inv.prodMk c2))).neg.prodMk c2.inv }
  have : CompactSpace (cocycleExtensionType hA) := inferInstanceAs (CompactSpace (A × V))
  have : TotallyDisconnectedSpace (cocycleExtensionType hA) := inferInstanceAs (TotallyDisconnectedSpace (A × V))
  let π : cocycleExtensionType hA →* V := .mk' (·.2) fun _ _ => rfl
  let κ : Multiplicative A →* cocycleExtensionType hA := .mk' (fun a => (a.toAdd, 1)) fun u v =>
    Prod.ext (Subtype.ext (show u.toAdd.1 + v.toAdd.1 = u.toAdd.1 + ψ 1 * v.toAdd.1 + z 1 1 by simp [hA.2.1])) (mul_one _).symm
  have hG : ProP p (cocycleExtensionType hA) := fun N o n => by
    have := N.quotient_finite_of_isOpen o
    refine IsPGroup.iff_card.1 fun q => ?_
    obtain ⟨q, rfl⟩ := QuotientGroup.mk'_surjective N q
    have := n.map π fun u => ⟨(0, u), rfl⟩
    obtain ⟨e, he⟩ := hV (N.map π) (isOpenMap_snd (X := A) _ o) inferInstance
    obtain ⟨y, a, hy⟩ : π (q ^ p ^ e) ∈ N.map π := map_pow π q _ ▸ he ▸ (N.map π).pow_index_mem (π q)
    obtain ⟨b, hb⟩ : ∃ b, q ^ p ^ e = κ b * y := ⟨.ofAdd (q ^ p ^ e * y⁻¹).1, eq_mul_of_mul_inv_eq (Prod.ext rfl (show π (_ * y⁻¹) = 1 by rw [map_mul, map_inv, hy, mul_inv_cancel]))⟩
    have t : Tendsto (fun n => κ (b ^ p ^ n)) atTop (𝓝 1) := Tendsto.prodMk_nhds (tendsto_subtype_rng.2 (by simpa using hp.mul_const b.toAdd.1)) tendsto_const_nhds
    obtain ⟨m, hm⟩ := (t.eventually (o.mem_nhds N.one_mem)).exists
    refine ⟨e + m, ?_⟩
    rw [pow_add, pow_mul, ← map_pow, hb, map_mul, show QuotientGroup.mk' N y = 1 from (QuotientGroup.eq_one_iff _).2 a, mul_one, ← map_pow, ← map_pow]
    exact (QuotientGroup.eq_one_iff _).2 hm
  obtain rfl : x = π ∘ w := funext fun i => (hx i).symm
  obtain ⟨s, ⟨s1, s2⟩, -⟩ := HyperbolicCurves.existsUnique_hom_of_isProPSurfaceGroup (MarkedSurfaceGroups.exists_index_eq_pow_of_proP₂ hG) hs (w ∘ .inl) (w ∘ .inr) (Prod.ext hw ((ProSigmaSurfaceGroups.rel_comp_map π _ _).symm.trans hs.2.1))
  have s3 : ∀ i, s (π (w i)) = w i := by
    rintro (i | i)
    exacts [congrFun s2 (.inl i), congrFun s2 (.inr i)]
  have s4 : π.comp s = .id V := (HyperbolicCurves.existsUnique_hom_of_isProPSurfaceGroup (MarkedSurfaceGroups.exists_index_eq_pow_of_proP₂ hV) hs _ _ hs.2.1).unique ⟨c2.comp s1, funext (by rintro (i | i) <;> exact congrArg π (s3 _))⟩ ⟨continuous_id, rfl⟩
  have s5 : ∀ u, π (s u) = u := DFunLike.congr_fun s4
  exact ⟨fun v => (s v).1.1, continuous_subtype_val.comp (c1.comp s1), fun u v => by
    have : (s u * s v).1.1 = (s u).1.1 + ψ (π (s u)) * (s v).1.1 + z (π (s u)) (π (s v)) := rfl
    rwa [← map_mul, s5, s5] at this, funext fun i => congrArg (·.1.1) (s3 i)⟩
end
theorem f3_holds : F3 := by
  intro p _ Q _ _ _ _ _ _ g a b G p2 hQ h1 h2 h3 O h x χ cr uv R _ _ _ _ e e₁ e₂ v c w ce c1 c2 he hc hv
  have fx := (foxVectorStatement_holds p Q g a b G p2 hQ h1 h2 h3 O h x χ cr uv).1
  obtain ⟨o, sf, cχ, hχ⟩ := uv
  classical
  refine ⟨?_, fun hw => ?_⟩
  · rintro ⟨b, -, hb, rfl⟩ M hM
    obtain ⟨φ, hφ⟩ := f3_mat _ _ (continuous_and_cocycle_of_mem_Zc₂ hc).2 (continuous_and_cocycle_of_mem_Zc₂ hv).2 hb
    obtain rfl : M = φ ∘ x := funext fun i => Units.ext (by rw [hM, ← hχ]; exact (hφ _).symm)
    exact (ProSigmaSurfaceGroups.rel_comp_map φ (x ∘ .inl) (x ∘ .inr)).trans (by rw [sf.2.1, map_one])
  set L := MvPowerSeries ((Fin h ⊕ Fin h) × Bool) ℤ_[p]
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen o).isCompact
  have : CompactSpace L := inferInstanceAs (CompactSpace (_ → ℤ_[p]))
  have : TotallyDisconnectedSpace L := inferInstanceAs (TotallyDisconnectedSpace (_ → ℤ_[p]))
  have hO : ProP p O := fun N n _ => by
    obtain ⟨e, he⟩ := MarkedSurfaceGroups.exists_index_eq_pow_of_proP₂ hQ ⟨N.map O.subtype, o.isOpenMap_subtype_val _ n⟩
    exact ((Nat.dvd_prime_pow Fact.out).1 (show N.index ∣ p ^ e by rw [← he]; exact Dvd.intro _ (Subgroup.index_map_subtype _).symm)).imp fun _ => And.right
  obtain ⟨f₁, d1, g1⟩ := exists_continuous_eval_mvPowerSeries (p := p) (fun i : Fin h ⊕ Fin h => X (i, true)) fun i => by simp
  obtain ⟨f₂, d2, g2⟩ := exists_continuous_eval_mvPowerSeries (p := p) (fun i : Fin h ⊕ Fin h => X (i, false)) fun i => by simp
  obtain rfl : e.comp f₁ = e₁ := continuous_eval_mvPowerSeries_ext (ce.comp d1) c1 fun i => by rw [RingHom.comp_apply, g1, (he i).1]
  obtain rfl : e.comp f₂ = e₂ := continuous_eval_mvPowerSeries_ext (ce.comp d2) c2 fun i => by rw [RingHom.comp_apply, g2, (he i).2]
  let u : (Fin h ⊕ Fin h) ⊕ (Fin h ⊕ Fin h) × (Fin h ⊕ Fin h) → R := Sum.elim w fun i => v (x i.1) * c (x i.2)
  let T : (_ → L) →+ R := .mk' (fun α => ∑ i, e (α i) * u i) fun α β => by simp [add_mul, Finset.sum_add_distrib, -Fintype.sum_sum_type]
  have cT : Continuous T := by show Continuous fun α : _ → L => ∑ i, e (α i) * u i; fun_prop
  have cR : Continuous T.rangeRestrict := cT.subtype_mk _
  have : CompactSpace T.range := isCompact_iff_compactSpace.1 (isCompact_range cT)
  have : T2Space (Multiplicative T.range) := inferInstanceAs (T2Space T.range)
  have td : TotallyDisconnectedSpace (Multiplicative T.range) := MarkedSurfaceGroups.totallyDisconnectedSpace_of_isOpenMap (AddMonoidHom.toMultiplicative T.rangeRestrict)
    (AddMonoidHom.isOpenQuotientMap_of_isQuotientMap (IsQuotientMap.of_surjective_continuous T.rangeRestrict_surjective cR)).isOpenMap cR
  have : TotallyDisconnectedSpace T.range := td
  have m1 : ∀ r, ∀ a ∈ T.range, e r * a ∈ T.range := by
    rintro r _ ⟨α, rfl⟩
    exact ⟨r • α, by simp [T, Finset.mul_sum, mul_assoc, -Fintype.sum_sum_type]⟩
  have m2 : ∀ i, u i ∈ T.range := fun i => ⟨Pi.single i 1, by simp [T, Pi.single_apply, apply_ite e, -Fintype.sum_sum_type]⟩
  set ψ₁ := (e.comp f₁).toMonoidHom.comp χ
  set ψ₂ := (e.comp f₂).toMonoidHom.comp χ
  have m3 : ∀ s t, v s * ψ₁ s * c t ∈ T.range := fun s t => by
    obtain ⟨α, hα, -⟩ := fx s
    obtain ⟨β, hβ, -⟩ := fx t
    rw [hα R _ c2 v hv, hβ R _ c1 c hc, mul_right_comm, mul_comm, Finset.sum_mul_sum]
    refine m1 _ _ (sum_mem fun i _ => sum_mem fun j _ => ?_)
    rw [mul_mul_mul_comm, mul_assoc]
    exact m1 _ _ (m1 _ _ (m2 (.inr (i, j))))
  have hA : (∀ s, ∀ a ∈ T.range, (ψ₂ * ψ₁) s * a ∈ T.range) ∧ (∀ a, (⟨_, m3 1 a⟩ : T.range) = 0) ∧
      ∀ r s t, v r * ψ₁ r * c s + v (r * s) * ψ₁ (r * s) * c t = (ψ₂ * ψ₁) r * (v s * ψ₁ s * c t) + v r * ψ₁ r * c (s * t) :=
    ⟨fun s a m => by rw [MonoidHom.mul_apply, mul_assoc]; exact m1 _ _ (m1 _ _ m), fun a => Subtype.ext (by simp [twistedCocycle_one (continuous_and_cocycle_of_mem_Zc₂ hv).2]),
      fun r s t => by rw [(continuous_and_cocycle_of_mem_Zc₂ hv).2, (continuous_and_cocycle_of_mem_Zc₂ hc).2, map_mul, MonoidHom.mul_apply]; ring⟩
  have k1 : Continuous ψ₁ := c1.comp cχ
  have k2 : Continuous ψ₂ := c2.comp cχ
  let π : cocycleExtensionType (z := fun s t => ⟨_, m3 s t⟩) hA →* O := .mk' (·.2) fun _ _ => rfl
  let y : _ → cocycleExtensionType (z := fun s t => ⟨_, m3 s t⟩) hA := fun i => (⟨w i, m2 (.inl i)⟩, x i)
  refine f3_ex (z := fun s t => ⟨_, m3 s t⟩) hA (k2.mul k1) (((((continuous_and_cocycle_of_mem_Zc₂ hv).1.mul k1).comp continuous_fst).mul ((continuous_and_cocycle_of_mem_Zc₂ hc).1.comp continuous_snd)).subtype_mk _) ?_ hO sf y (fun _ => rfl) (Subtype.ext ?_)
  · simpa [Function.comp_def] using ((ce.comp WithPiTopology.continuous_C).tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℤ_[p])) (by simpa using inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)))
  · obtain ⟨φ, hφ⟩ := f3_mat (ψ₁.comp π) (ψ₂.comp π) (v := v ∘ π) (c := c ∘ π) (b := fun s => s.1.1) (fun s t => (continuous_and_cocycle_of_mem_Zc₂ hc).2 s.2 t.2) (fun s t => (continuous_and_cocycle_of_mem_Zc₂ hv).2 s.2 t.2) fun _ _ => rfl
    have := (hφ _).symm.trans (congrArg Units.val ((ProSigmaSurfaceGroups.rel_comp_map φ (y ∘ .inl) (y ∘ .inr)).symm.trans (hw (φ ∘ y) fun i => by rw [← hχ]; exact hφ _)))
    exact congrFun (congrFun this 0) 2
end ProPGrothendieck.IR
