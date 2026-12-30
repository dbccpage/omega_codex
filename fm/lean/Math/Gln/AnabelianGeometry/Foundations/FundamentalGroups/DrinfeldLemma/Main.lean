import Gln.AnabelianGeometry.Foundations.FundamentalGroups.DrinfeldLemma.FiniteDeterminant
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.DrinfeldLemma.SimpleSubrepresentation
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Equidistribution.Moments
noncomputable section
open Classical Matrix Kronecker TensorProduct
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
open RigF SpecializationOpenStabilizer RigD RigE RigI FrobeniusDegreeDensity FrobeniusElementExistence₄ TraceDivisibilityCharacters.KOfC
theorem rig_of (hp : Pts) (hc : Cheb) (hn : Nrm) (hf : CompactMatrixGroups.Fac) : Rig := by
  rintro ka kb _ _ _ l _ A _ _ _ B _ _ _ D _ _ _ e d R b hb tA tB hd h1 ⟨F, hF⟩ hR hG b1 H
  have := hb.1
  have : CompactSpace (FractionFieldGaloisGroup D) := absoluteGaloisCompact_holds _
  let fA : A →ₐ[ka] D := e.toAlgHom.comp Algebra.TensorProduct.includeLeft
  let fB : B →ₐ[ka] D := e.toAlgHom.comp Algebra.TensorProduct.includeRight
  have h : IsTensorProductOfAlgHoms fA fB := by
    have : Algebra.TensorProduct.productMap fA fB = e.toAlgHom := by ext <;> simp [fA, fB, ← Algebra.TensorProduct.one_def]
    rw [IsTensorProductOfAlgHoms, this]; exact e.bijective
  obtain ⟨⟨eA, hA⟩, a0⟩ := localSystemRestriction_holds ka kb A D fA (e.injective.comp (Algebra.TensorProduct.includeLeft_injective (S := ka) (algebraMap ka B).injective))
  obtain ⟨⟨eB, hB⟩, b0⟩ := localSystemRestriction_holds ka kb B D fB (e.injective.comp (Algebra.TensorProduct.includeRight_injective (algebraMap ka A).injective))
  obtain ⟨rA, a1, a2, a3, -⟩ := a0 eA hA
  obtain ⟨rB, c1, c2, c3, -⟩ := b0 eB hB
  have a4 : ∀ g i, (∀ u, g (eA u) = eA (i u)) → rA g = i := fun g i H => AlgEquiv.ext fun u => eA.injective ((a2 g u).symm.trans (H u))
  have c4 : ∀ g i, (∀ u, g (eB u) = eB (i u)) → rB g = i := fun g i H => AlgEquiv.ext fun u => eB.injective ((c2 g u).symm.trans (H u))
  have a5 : ∀ i, Geo i → ∃ g, rB g = 1 ∧ rA g = i := fun i hi => (onto hb h.symm hB hA i hi).imp fun g x => ⟨c4 g 1 x.1, a4 g i x.2⟩
  have c5 : ∀ i, Geo i → ∃ g, rA g = 1 ∧ rB g = i := fun i hi => (onto hb h hA hB i hi).imp fun g x => ⟨a4 g 1 x.1, c4 g i x.2⟩
  have FA := ((a3 F).2 1).1.1 hF
  have FB := ((c3 F).2 1).1.1 hF
  have onB : Function.Surjective rB := top FB rB.range (isCompact_range c1).isClosed ⟨F, rfl⟩ fun g hg => (c5 g hg).imp fun _ x => x.2
  have tv : ∀ m, rA m = 1 → rB m = 1 → R.ρ m = 1 := fun m x y => triv hp hc hb h hA hB h1 hd hF
    (fun σ => (onB σ).imp fun g (z : rB g = σ) u => z ▸ c2 g u) R hR b b1 H m (fun u => by rw [a2, x]; rfl) fun u => by rw [c2, y]; rfl
  let ρ : FractionFieldGaloisGroup D →* Matrix (Fin R.d) (Fin R.d) (PadicAlgCl l) := (Units.coeHom _).comp R.ρ
  obtain ⟨n, P, P', n1, pp, st, sp⟩ := RigG.mat hG.1 ρ rB.ker rA.ker F (fun x hx y hy => by
    have := tv (x * y * (y * x)⁻¹) (by simp [MonoidHom.mem_ker.1 hy]) (by simp [MonoidHom.mem_ker.1 hx])
    rw [map_mul, map_inv, mul_inv_eq_one] at this
    rw [← map_mul, ← map_mul]; exact congrArg Units.val this) (eq_top_iff.2 (hG.2.ge.trans (Submodule.span_mono (Set.image_mono fun g hg => by
      obtain ⟨x, x1, x2⟩ := a5 _ ((a3 g).1.1 hg)
      exact ⟨x, x1, x⁻¹ * g, by simp [MonoidHom.mem_ker, x2], by simp⟩))))
  have mu : ∀ x y, ρ y * P = P * (P' * ρ y * P) → P' * ρ (x * y) * P = P' * ρ x * P * (P' * ρ y * P) := fun x y hy => by
    rw [Matrix.mul_assoc (P' * ρ x), ← hy, map_mul]; simp only [Matrix.mul_assoc]
  let St : Subgroup (FractionFieldGaloisGroup D) :=
    { carrier := {g | ρ g * P = P * (P' * ρ g * P)}
      one_mem' := by simp [pp]
      mul_mem' := fun {x y} hx hy => by
        change _ = _
        rw [mu x y hy, ← Matrix.mul_assoc P, ← hx, Matrix.mul_assoc, ← hy, map_mul, Matrix.mul_assoc]
      inv_mem' := fun {x} hx => by
        have := mu x⁻¹ x hx
        rw [inv_mul_cancel, map_one, Matrix.mul_one, pp, eq_comm, mul_eq_one_comm] at this
        change _ = _
        rw [← Matrix.mul_one (ρ x⁻¹ * P), ← this, ← Matrix.mul_assoc, Matrix.mul_assoc _ P, ← hx, ← Matrix.mul_assoc (ρ x⁻¹), ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul] }
  have ρc : Continuous ρ := continuous_matrix R.cont
  have Sc : IsClosed (St : Set (FractionFieldGaloisGroup D)) := isClosed_eq (by fun_prop) (by fun_prop)
  let G1 := (Subgroup.zpowers (rB F)).topologicalClosure.comap rB
  have g1 : G1 ≤ St := fun g hg => by
    obtain ⟨s, hs, x⟩ := Subgroup.topologicalClosure_minimal (Subgroup.zpowers (rB F)) (t := St.map rB) (Subgroup.zpowers_le.2 ⟨F, st F (Or.inr rfl), rfl⟩) (c1.isClosedMap _ Sc) hg
    simpa using St.mul_mem hs (st (s⁻¹ * g) (Or.inl (by simp [MonoidHom.mem_ker, x])))
  have g2 : ∀ g, rB g = 1 → g ∈ G1 := fun g x => Subgroup.mem_comap.2 (x ▸ one_mem _)
  have : CompactSpace G1 := isCompact_iff_compactSpace.1 ((Subgroup.isClosed_topologicalClosure _).preimage c1).isCompact
  have g3 : Continuous (rA.comp G1.subtype) := a1.comp continuous_subtype_val
  obtain ⟨ρT, T1, T2, hT⟩ := down (l := l) (rA.comp G1.subtype) g3 (top FA (rA.comp G1.subtype).range (isCompact_range g3).isClosed
      ⟨⟨F, Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)⟩, rfl⟩ fun g hg => let ⟨x, x1, x2⟩ := a5 g hg; ⟨⟨x, g2 x x1⟩, x2⟩)
    ⟨⟨fun g => P' * ρ g * P, by simp [pp]⟩, fun x y => mu _ _ (g1 y.2)⟩ (((HasEntriesInCoefficientAlgebra.const P').mul (HasEntriesInCoefficientAlgebra.sy R _ continuous_subtype_val)).mul (HasEntriesInCoefficientAlgebra.const P)) fun g hg => by
      have := tv g hg (sec FB _ g.2 ((c3 _).1.1 ((a3 _).1.2 (by rw [show rA g = 1 from hg]; exact fun _ _ => rfl))))
      simp [ρ, this, pp]
  have hT : ∀ g, rB g = 1 → (ρT (rA g)).val = P' * ρ g * P := fun g x => hT ⟨g, g2 g x⟩
  obtain ⟨a', a'0, pa⟩ := pt hb h hA hB d hd.1
  obtain ⟨c', c'0, pc⟩ := pt hb h.symm hB hA d hd.1
  obtain ⟨_, ⟨a, rfl⟩, na, -⟩ := (hp ka kb l A hb tA).1 a' a'0
  obtain ⟨_, ⟨c, rfl⟩, nc, -⟩ := (hp ka kb l B hb tB).1 c' c'0
  replace pa := fun (x : A →ₐ[ka] kb) (hx : x (a' * a) ≠ 0) => pa x (left_ne_zero_of_mul (map_mul x a' a ▸ hx))
  replace pc := fun (x : B →ₐ[ka] kb) (hx : x (c' * c) ≠ 0) => pc x (left_ne_zero_of_mul (map_mul x c' c ▸ hx))
  obtain ⟨ρS, S1, S2, s1, s2, s3, s4⟩ := nrm hn hb na ⟨n, ρT, T1, T2⟩ (fun x hx i hi => by
    obtain ⟨z, g, z1, z2, z3, z4⟩ := (pa x hx).2 i hi
    rw [← a4 g i z3]
    exact Units.ext ((hT g (c4 g 1 z4)).trans (by simp [ρ, hR.2.2.1 z z1 g z2, pp]))) ⟨n1, eq_top_iff.2 (sp.ge.trans (Submodule.span_mono (by
      rintro _ ⟨g, hg, rfl⟩; exact ⟨_, hT g hg⟩)))⟩
  have ge : ∀ g, rB g = 1 → Geo (rA g) := fun g x => (a3 g).1.1 ((c3 g).1.2 (x ▸ fun _ _ => rfl))
  have hS : ∀ g, rB g = 1 → (ρS (rA g)).val = P' * ρ g * P := fun g x => (s4 _ (ge g x)).trans (hT g x)
  dsimp only at ρS S1 S2 s1 s2 s3 hS
  have : NeZero n := ⟨by omega⟩
  obtain ⟨m, τ, Q, Q', t1, q1, q2, t2⟩ := hf _ (FractionFieldGaloisGroup D) rB.ker R.d n ρ ((Units.coeHom _).comp (ρS.comp rA)) hR.1.2
    (by rw [← sp]; exact congrArg _ (Set.image_congr hS)) ⟨P, fun x => by rw [x, Matrix.mul_zero] at pp; exact zero_ne_one pp, fun g hg => (st g (Or.inl hg)).trans (congrArg _ (hS g hg).symm)⟩
  replace t2 : ∀ g, (R.ρ g).val * Q = Q * (ρS (rA g)).val ⊗ₖ τ g := t2
  have t3 : ∀ g, Q' * (R.ρ g).val * Q = (ρS (rA g)).val ⊗ₖ τ g := fun g => by rw [Matrix.mul_assoc, t2, ← Matrix.mul_assoc, q2, Matrix.one_mul]
  have m1 : 1 ≤ m := Nat.pos_of_ne_zero (by
    rintro rfl
    simpa [mul_apply] using congrFun (congrFun q1 ⟨0, hG.1⟩) ⟨0, hG.1⟩)
  obtain ⟨ρU, U1, U2, hU⟩ := down (l := l) rB c1 onB τ (fun i j => by
    have k1 : HasEntriesInCoefficientAlgebra fun g => (ρS (rA g)⁻¹).val ⊗ₖ (1 : Matrix (Fin m) (Fin m) (PadicAlgCl l)) := fun u v =>
      (ContinuousCoefficientAlgebra l ∅).mul_mem (HasEntriesInCoefficientAlgebra.sy ⟨n, ρS, S1, S2⟩ _ a1.inv u.1 v.1) (HasEntriesInCoefficientAlgebra.const 1 u.2 v.2)
    have := k1.mul (((HasEntriesInCoefficientAlgebra.const Q').mul (HasEntriesInCoefficientAlgebra.sy R id continuous_id)).mul (HasEntriesInCoefficientAlgebra.const Q)) (0, i) (0, j)
    simp only [id, t3, ← mul_kronecker_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one] at this
    simpa using this) t1
  dsimp only at hU
  have u1 : (⟨m, ρU, U1, U2⟩ : LadicGaloisSystem l B).IsGeometricallySimple := ⟨m1, by
    let Λ : Matrix (Fin R.d) (Fin R.d) (PadicAlgCl l) →ₗ[PadicAlgCl l] Matrix (Fin m) (Fin m) (PadicAlgCl l) :=
      { toFun := fun X => (Q' * X * Q).submatrix (0, ·) (0, ·)
        map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul]; rfl
        map_smul' := fun c X => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
    refine eq_top_iff.2 fun (Y : Matrix (Fin m) (Fin m) (PadicAlgCl l)) _ => ?_
    have := (Submodule.span_le (p := (Submodule.span (PadicAlgCl l) ((fun g => (ρU g).val) '' {g | Geo g})).comap Λ)).2 ?_ (hG.2.ge (Submodule.mem_top (x := Q * ((1 : Matrix (Fin n) (Fin n) (PadicAlgCl l)) ⊗ₖ Y) * Q')))
    · convert Submodule.mem_comap.1 this
      ext i j
      simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_assoc, q2, Matrix.mul_one]
      simp [← Matrix.mul_assoc, q2]
    · rintro _ ⟨g, hg, rfl⟩
      have : Λ (R.ρ g).val = (ρS (rA g)).val 0 0 • (ρU (rB g)).val := by ext i j; simp [Λ, t3, hU]
      exact Submodule.mem_comap.2 (this ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (c3 g).1.1 hg, rfl⟩))⟩
  have u2 : (⟨m, ρU, U1, U2⟩ : LadicGaloisSystem l B).HasFiniteDeterminant := by
    refine ((hR.2.1.image2 (fun x y => x / y ^ m) s2).preimage' (f := (· ^ n)) fun w _ => ((Polynomial.nthRoots n w).toFinset.finite_toSet).subset fun x hx => by
      simpa [Polynomial.mem_nthRoots n1] using hx).subset ?_
    rintro _ ⟨g, rfl⟩
    obtain ⟨g, rfl⟩ := onB g
    refine ⟨_, ⟨g, rfl⟩, _, ⟨rA g, rfl⟩, ?_⟩
    have := congrArg det (t3 g)
    rw [det_conj_of_mul_eq_one q2 q1, det_kronecker, Fintype.card_fin, Fintype.card_fin] at this
    dsimp only
    rw [this, hU, mul_div_cancel_left₀ _ (pow_ne_zero _ (isUnits_det_units _).ne_zero)]
  have u3 : (⟨m, ρU, U1, U2⟩ : LadicGaloisSystem l B).Unr kb ka (c' * c) := fun x hx i hi => by
    obtain ⟨z, g, z1, z2, z3, z4⟩ := (pc x hx).2 i hi
    have := t3 g
    rw [hR.2.2.1 z z1 g z2, a4 g 1 z4, map_one, Units.val_one, Matrix.mul_one, q2, ← hU, c4 g i z3] at this
    ext u v
    simpa [one_apply] using (congrFun (congrFun this (0, u)) (0, v)).symm
  refine ⟨_, _, _, _, na, nc, ⟨s1, s2, s3, pure hp hb na hd fA rA (fun g n => ((a3 g).2 n).2) (fun x hx => (pa x hx).1) R hR _ s2 s3 fun g => ?_⟩,
    ⟨⟨m1, eq_top_iff.2 (u1.2.ge.trans (Submodule.span_mono (Set.image_subset_range _ _)))⟩, u2, u3,
      pure hp hb nc hd fB rB (fun g n => ((c3 g).2 n).2) (fun x hx => (pc x hx).1) R hR _ u2 u3 fun g => ?_⟩,
    ⟨n1, eq_top_iff.2 (sp.ge.trans (Submodule.span_mono ?_))⟩, u1, fun k hk z hz x hx y hy hxy => ?_⟩
  · obtain ⟨β, hβ⟩ := Multiset.card_pos_iff_exists_mem.1 ((card_charpoly_roots₂ (τ g)).symm ▸ m1)
    exact ⟨β, fun x hx => mul_mem_roots_charpoly_of_kronecker q2 (t2 g) hx hβ⟩
  · obtain ⟨β, hβ⟩ := Multiset.card_pos_iff_exists_mem.1 ((card_charpoly_roots₂ (ρS (rA g)).val).symm ▸ n1)
    exact ⟨β, fun x hx => mul_comm β x ▸ mul_mem_roots_charpoly_of_kronecker q2 (t2 g) hβ (hU g ▸ hx)⟩
  · rintro _ ⟨g, hg, rfl⟩; exact ⟨_, ge g hg, hS g hg⟩
  · obtain rfl : z.comp fA = x := AlgHom.ext fun u => by simpa [fA] using hxy u 1
    obtain rfl : z.comp fB = y := AlgHom.ext fun u => by simpa [fB] using hxy 1 u
    obtain ⟨g, hg⟩ := exists_Frb_of_mem_PQ hp hb hd hz
    rw [tr_eq hp hb hd hR.2.2.1 hz.1 hg, tr_eq hp hb na s3 hx.1 (((a3 g).2 k).2 z hg), tr_eq hp hb nc u3 hy.1 (((c3 g).2 k).2 z hg), ← map_inv, ← map_inv]
    dsimp only
    rw [hU, ← trace_kronecker, ← t3, trace_mul_cycle, q1, Matrix.one_mul]
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
