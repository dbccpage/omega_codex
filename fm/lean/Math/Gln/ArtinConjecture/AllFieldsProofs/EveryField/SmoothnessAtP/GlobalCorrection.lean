import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SmoothnessAtP.LocalH2
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SmoothnessAtP.CentralDefectCorrection
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SmoothnessAtP.CoordinateContinuity
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Smoothness.JacobianCriterion
import Gln.ArtinConjecture.AllFields.GaloisPoints.FramedLifting.UnramifiedCochains
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.SmoothnessAtP.CentralUnits
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LiftingAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA Filter IsLocalRing Function Gal

theorem glob {p : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} (deep : S.IsDeep) {n : ℕ}
    {Λ R U B κ : Type} [CommRing Λ] [IsCNL Λ] [CommRing R] [Algebra Λ R] [CommRing U] [IsCNL U] [Algebra Λ U]
    [CommRing B] [IsCNL B] [IsDomain B] [Field κ] [CharZero κ] [Algebra B κ] [IsFractionRing B κ] (hpB : (p : B) ∈ maximalIdeal B)
    (no : IsUnobstructedAtLevel S (Representation.trivial B D.K.K.toSubgroup κ))
    (f : R →+* U) (φ : U →+* B) (oφ : Surjective φ) (ε : κ →+ R) (o : Surjective (algebraMap Λ U))
    (sm : ArtinAllFields.EF.Smo.Small Λ B f ((algebraMap B κ).comp φ) ε)
    (t : Fin n → R) (Y : D.K.G → Mat n R)
    (Ymul : ∀ g h, Y (g * h) = triangularAlgebraMul t (Y g) (Y h)) (Yunr : ∀ g ∈ inertiaOff D.K.G S.set, Y g = 1)
    (Ycont : ∀ i k, IsCont Λ fun g => Y g i k)
    (Ychart : ∀ v : D.K.Prime, v ∈ S.primes → ¬ Wild v → Ot.of t (Y (tau v)) ∈ Algebra.adjoin R {Ot.of t (Y (frob v))})
    (xU : D.K.G → El n U) (xmul : ∀ g h, xU (g * h) = groupLaw₂ (f ∘ t) (xU g) (xU h)) (xone : xU 1 = 1)
    (xunr : ∀ g ∈ inertiaOff D.K.G S.set, xU g = 1) (xcont : ∀ a : ElementCoordinate n, IsCont U fun g => a.val (xU g))
    (xy : ∀ g, (xU g).y = (Y g).map f) :
    ∃ x : D.K.G → El n R, (∀ g h, x (g * h) = groupLaw₂ t (x g) (x h)) ∧ x 1 = 1 ∧ (∀ g ∈ inertiaOff D.K.G S.set, x g = 1) ∧
      (∀ g, (x g).y = Y g) ∧ (∀ g, (x g).map f = xU g) ∧ ∀ a : ElementCoordinate n, IsCont Λ fun g => a.val (x g) := by
  classical
  have : IsLocalHom f := sm.isLocalHom
  have sq (a b : κ) : ε a * ε b = 0 := by rw [sm.mul, sm.zero, map_zero, zero_mul, map_zero]
  let fL : R →ₗ[Λ] U :=
    { toFun := f, map_add' := f.map_add, map_smul' := fun a r => by simp only [Algebra.smul_def, map_mul, sm.alg, RingHom.id_apply] }
  have sec (j : Fin n) : ∃ s : U → R, (∀ y, f (s y) = y) ∧ IsCont Λ fun g : D.K.G => s ((xU g).e j) :=
    Sha.exists_section ((Smo.cont_of_onto o).1 (xcont (.e j))) fL sm.onto
  choose s hs cs using sec
  let x0 : D.K.G → El n R := fun g => ⟨Y g, fun j => s j ((xU g).e j)⟩
  have obj613 (g : D.K.G) : (x0 g).map f = xU g := El.ext (by simp [x0, xy]) (funext fun j => hs j _)
  have hco (a) : IsCont Λ fun g => co (x0 g) a := by
    rcases a with ⟨i, k⟩ | j
    exacts [Ycont i k, cs j]
  have obj614 (g : D.K.G) : IsUnit (TriangularMonoid.of t (x0 g)) := by
    refine isUnit_of_map f ?_
    rw [obj613]
    exact ⟨⟨TriangularMonoid.of (f ∘ t) (xU g), TriangularMonoid.of (f ∘ t) (xU g⁻¹), by rw [← TriangularMonoid.of_groupMul, ← xmul, mul_inv_cancel, xone, TriangularMonoid.of_one],
      by rw [← TriangularMonoid.of_groupMul, ← xmul, inv_mul_cancel, xone, TriangularMonoid.of_one]⟩, rfl⟩
  let r : D.K.G → (TriangularMonoid t)ˣ := fun g => (obj614 g).unit
  have rv (g : D.K.G) : (r g).val = TriangularMonoid.of t (x0 g) := IsUnit.unit_spec _
  have obj615 (a k : D.K.G) (hk : k ∈ inertiaOff D.K.G S.set) : x0 (a * k) = x0 a := by
    simp only [x0, Ymul, Yunr k hk, orderMul_one, xmul, xunr k hk, groupMul_one]
  have x0y (g : D.K.G) : (x0 g).y = Y g := rfl
  have x0e (g : D.K.G) (j : Fin n) : (x0 g).e j = s j ((xU g).e j) := rfl
  clear_value x0 r
  have hδ (a b : D.K.G) (j : Fin n) : f ((groupLaw₂ t (x0 a) (x0 b)).e j - (x0 (a * b)).e j) = 0 := by
    have h1 : f ((groupLaw₂ t (x0 a) (x0 b)).e j) = (xU (a * b)).e j := by
      have := congrArg (fun g : El n U => g.e j) (map_groupMul t f (x0 a) (x0 b))
      simp only [El.map_e, Function.comp_apply, obj613] at this
      rw [this, xmul]
    rw [map_sub, h1, x0e, hs, sub_self]
  choose m hm using fun a b j => (sm.ker _).1 (hδ a b j)
  have hw (g : D.K.G) (j : Fin n) :
      ((algebraMap B κ).comp φ) (f ((x0 g).a t j)) * ((algebraMap B κ).comp φ) (f ((x0 g⁻¹).a t j)) = 1 := by
    rw [Rep.map_a f, Rep.map_a f, obj613, obj613, ← map_mul, ← a_groupMul, ← xmul, mul_inv_cancel, xone, a_one, map_one]
  let c : D.K.G → D.K.G → Fin n → κ := fun a b j => ((algebraMap B κ).comp φ) (f ((x0 (a * b)⁻¹).a t j)) * m a b j
  have hc (a b : D.K.G) : r a * r b = centralUnit t ε sq (c a b) * r (a * b) := by
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, rv, rv, rv, centralUnit_val, ← TriangularMonoid.of_groupMul, ← TriangularMonoid.of_groupMul, gmul_mk_one_left]
    refine congrArg _ (El.ext ?_ (funext fun j => ?_))
    · simp [x0y, Ymul]
    · show _ = _ + _ * ε (((algebraMap B κ).comp φ) (f ((x0 (a * b)⁻¹).a t j)) * m a b j)
      rw [sm.mul, ← mul_assoc, hw, one_mul, hm]; ring
  have cc : IsCont B fun g : D.K.G × D.K.G => c g.1 g.2 := by
    refine IsCont.pi fun j => (sm.cont _).2 ?_
    have e1 (g : D.K.G × D.K.G) : ε (c g.1 g.2 j) =
        (x0 (g.1 * g.2)⁻¹).a t j * ((groupLaw₂ t (x0 g.1) (x0 g.2)).e j - (x0 (g.1 * g.2)).e j) := by
      show ε (((algebraMap B κ).comp φ) (f ((x0 (g.1 * g.2)⁻¹).a t j)) * m g.1 g.2 j) = _
      rw [← sm.mul, hm]
    refine (IsCont.mul ?_ ?_).congr fun g => (e1 g).symm
    · exact (isCont_a (t := fun _ : D.K.G => t) (g := x0) (fun _ => IsCont.const _) hco j).comp
        (f := fun g : D.K.G × D.K.G => (g.1 * g.2)⁻¹) (by fun_prop)
    · exact (isCont_coordinate_groupMul (t := fun _ : D.K.G × D.K.G => t) (g := fun g => x0 g.1) (h := fun g => x0 g.2) (fun _ => IsCont.const _)
        (fun a => (hco a).comp continuous_fst) (fun a => (hco a).comp continuous_snd) (.inr j)).sub
        (((cs j).comp (f := fun g : D.K.G × D.K.G => g.1 * g.2) (by fun_prop)).congr fun g => (x0e _ j).symm)
  clear_value c
  have iX {a b : Fin n → κ} {x : (TriangularMonoid t)ˣ} (h : centralUnit t ε sq a * x = centralUnit t ε sq b * x) : a = b :=
    centralUnit_injective t ε sq sm.inj (mul_right_cancel h)
  have key (a b d : D.K.G) : c a b + c (a * b) d = c b d + c a (b * d) := by
    have L : r a * r b * r d = centralUnit t ε sq (c a b + c (a * b) d) * r (a * b * d) := by
      rw [hc a b, mul_assoc, hc (a * b) d, ← mul_assoc, centralUnit_mul]
    have R : r a * (r b * r d) = centralUnit t ε sq (c b d + c a (b * d)) * r (a * (b * d)) := by
      rw [hc b d, ← mul_assoc, ← centralUnit_comm t ε sq, mul_assoc, hc a (b * d), ← mul_assoc, centralUnit_mul]
    rw [mul_assoc a b d] at L
    exact iX (L.symm.trans ((mul_assoc _ _ _).trans R))
  obtain ⟨m0, v, hv⟩ : ∃ (m0 : ℕ) (v : Fin m0 → D.K.Prime), IsReps D.K.K S.set fun i => (v i).place := by
    obtain ⟨m0, v, h⟩ := S.isLevel.toIsPrimeSet.exists_reps
    have mv (i) := D.K.mover_mem (v i)
    refine ⟨m0, fun i => D.K.prime (v i), ?_⟩
    simp only [← D.K.mover_smul]
    refine ⟨fun i => S.isLevel.stable _ (mv i) _ (h.mem i), fun w hw => ?_,
      fun i j g hg e => h.inj i j _ (mul_mem (inv_mem (mv j)) (mul_mem hg (mv i))) (by rw [mul_smul, mul_smul, e, inv_smul_smul])⟩
    obtain ⟨i, g, hg, e⟩ := h.surj w hw
    exact ⟨i, _, mul_mem hg (inv_mem (mv i)), by rwa [mul_smul, inv_smul_smul]⟩
  have loc : ∀ i ∈ {i | (v i).place ∈ pPlaces p}, ∃ t' : D.K.G → Fin n → κ,
      IsCont B (fun g : LocalPair.LG D.K.K (v i).place => t' (LocalPair.incl _ g)) ∧
      ∀ a b : D.K.G, (a : 𝔾 p) ∈ (v i).place.D → (b : 𝔾 p) ∈ (v i).place.D → c a b = t' b - t' (a * b) + t' a := by
    intro i hi
    have ci : Continuous fun g : LocalPair.LG D.K.K (v i).place × LocalPair.LG D.K.K (v i).place =>
        (LocalPair.incl _ g.1, LocalPair.incl _ g.2) := by
      have : Continuous (LocalPair.incl (K := D.K.K) (v i).place) := continuous_subtype_val.subtype_mk _
      fun_prop
    have cr (j : Fin n) : IsCont B fun g : LocalPair.LG D.K.K (v i).place × LocalPair.LG D.K.K (v i).place =>
        c (LocalPair.incl _ g.1) (LocalPair.incl _ g.2) j :=
      ((cc.map (LinearMap.proj j)).comp ci).congr fun _ => rfl
    have loc1 (j : Fin n) := local_two_cocycle_eq_coboundary (D := D) hi B κ hpB (fun a b => c (LocalPair.incl _ a) (LocalPair.incl _ b) j)
      (cr j) fun a b d => by
        have := congrFun (key (LocalPair.incl _ a) (LocalPair.incl _ b) (LocalPair.incl _ d)) j
        simp only [Pi.add_apply, map_mul] at this ⊢
        linear_combination this
    choose u uc hu using loc1
    refine ⟨fun g j => if h : (g : 𝔾 p) ∈ (v i).place.D then u j ⟨g, Subgroup.mem_inf.2 ⟨h, g.2⟩⟩ else 0,
      IsCont.pi fun j => (uc j).congr fun g => ?_, fun a b ha hb => funext fun j => ?_⟩
    · have hg : ((LocalPair.incl (K := D.K.K) (v i).place g : D.K.G) : 𝔾 p) ∈ (v i).place.D := (Subgroup.mem_inf.1 g.2).1
      beta_reduce
      rw [dif_pos hg]
      rfl
    · have := hu j ⟨a, Subgroup.mem_inf.2 ⟨ha, a.2⟩⟩ ⟨b, Subgroup.mem_inf.2 ⟨hb, b.2⟩⟩
      show c a b j = dite _ _ _ - dite _ _ _ + dite _ _ _
      rw [dif_pos ha, dif_pos hb, dif_pos (show ((a * b : D.K.G) : 𝔾 p) ∈ (v i).place.D from mul_mem ha hb)]
      exact this
  have dp : ∀ i ∉ {i | (v i).place ∈ pPlaces p}, ∃ τ φ' : D.K.G, Marked.IsDeep ⟨(v i).place, τ, φ'⟩ D.K.K ∧ τ * φ' = φ' * τ ∧
      r τ * r φ' = r φ' * r τ := by
    intro i hi
    have mem : v i ∈ S.primes := S.mem_primes.2 (hv.mem i)
    have dv : Deep (v i) := (deep _ (hv.mem i)).resolve_left hi
    refine ⟨tau (v i), frob (v i), dv.marked, Framed.tau_comm dv, Units.ext ?_⟩
    rw [Units.val_mul, Units.val_mul, rv, rv, ← TriangularMonoid.of_groupMul, ← TriangularMonoid.of_groupMul]
    exact congrArg _ (groupLaw_comm_of_mem_adjoin (g := x0 (tau (v i))) (h := x0 (frob (v i))) t (Y (frob (v i))) (by rw [x0y]; exact Ychart _ mem hi)
      (by rw [x0y]; exact Algebra.subset_adjoin (Set.mem_singleton _)))
  obtain ⟨u, uc, uu, uh⟩ := exists_fix (K := D.K.K) (S := S.set) (v := fun i => (v i).place) (Z := {i | (v i).place ∈ pPlaces p})
    S.isLevel.stable (solv_pi (ι := Fin n) no hv) (centralUnit t ε sq) (centralUnit_mul t ε sq) (centralUnit_injective t ε sq sm.inj) (centralUnit_comm t ε sq)
    r c hc cc (fun a k hk => Units.ext (by rw [rv, rv, obj615 a k hk])) loc dp
  let x : D.K.G → El n R := fun g => groupLaw₂ t ⟨1, ε ∘ (-u g)⟩ (x0 g)
  have hx (g : D.K.G) : (centralUnit t ε sq (-u g) * r g).val = TriangularMonoid.of t (x g) := by rw [Units.val_mul, rv, centralUnit_val]; rfl
  have xhom (a b : D.K.G) : x (a * b) = groupLaw₂ t (x a) (x b) := by
    have := congrArg Units.val (uh a b)
    rw [Units.val_mul, hx, hx, hx, ← TriangularMonoid.of_groupMul] at this
    exact ((TriangularMonoid.of t).injective this).symm
  have x1 : x 1 = 1 := by
    have h := uh 1 1
    rw [mul_one] at h
    have h1 : centralUnit t ε sq (-u 1) * r 1 = 1 := mul_left_cancel (h.trans (mul_one _).symm)
    have := hx 1
    rw [h1, Units.val_one] at this
    exact (TriangularMonoid.of t).injective (this.symm.trans (TriangularMonoid.of_one t).symm)
  have xunr (a k : D.K.G) (hk : k ∈ inertiaOff D.K.G S.set) : x (a * k) = x a := by
    simp only [x, uu a k hk, obj615 a k hk]
  have hc1 (a) : IsCont Λ fun g => co (⟨1, ε ∘ (-u g)⟩ : El n R) a := by
    rcases a with ⟨i, k⟩ | j
    · exact IsCont.const ((1 : Mat n R) i k)
    · exact (sm.cont (fun g => -u g j)).1 ((uc.map (LinearMap.proj j)).neg)
  refine ⟨x, xhom, x1, fun g hg => ?_, fun g => ?_, fun g => ?_, fun a => isCont_val (fun b => ?_) a⟩
  · have := xunr 1 g hg
    rwa [one_mul, x1] at this
  · simp [x, gmul_mk_one_left, x0y]
  · have e : El.map f (⟨1, ε ∘ (-u g)⟩ : El n R) = 1 := El.ext (by simp) (funext fun j => by simp [sm.zero])
    show (groupLaw₂ t _ _).map f = _
    rw [map_groupMul, obj613, e, one_groupMul]
  · exact isCont_coordinate_groupMul (t := fun _ : D.K.G => t) (g := fun g => (⟨1, ε ∘ (-u g)⟩ : El n R)) (h := x0) (fun _ => IsCont.const _) hc1 hco b

end ArtinAllFieldsProofs.LiftingAtP
