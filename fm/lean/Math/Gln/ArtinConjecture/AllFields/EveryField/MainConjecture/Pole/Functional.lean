import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Pole.Parameter
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
open scoped Matrix
noncomputable section
namespace ArtinAllFields.EF.MC.CohomologyPosition.Fn
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk ArtinSoluble.CA IsLocalRing Filter Topology

section
variable {G H ι ι' A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (c : Form G ι A)

theorem map_map (g : B →+* C) : (c.map f).map g = c.map (g.comp f) := Finsupp.ext fun _ => rfl
theorem val_map (z) : (c.map f).val z = c.sum fun a r => f r * z a.1 a.2 := Finsupp.sum_mapRange_index (by simp)
theorem map_val (z) : f (c.val z) = (c.map f).val fun g i => f (z g i) := by rw [val_map]; simp [Form.val, Finsupp.sum]
theorem val_push (φ : G → H) (z) : (c.push φ).val z = c.val fun g => z (φ g) := Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])
theorem map_push (φ : G → H) : (c.push φ).map f = (c.map f).push φ := (Finsupp.mapDomain_mapRange _ _ _ _ f.map_add).symm

variable [Fintype ι'] (X : Matrix ι ι' A)

theorem comp_eq : c.comp X = Finsupp.linearCombination A (fun a => ∑ k, .single (a.1, k) (X a.2 k)) c := by
  simp only [Form.comp, Finsupp.linearCombination_apply, Finset.smul_sum, Finsupp.smul_single, smul_eq_mul]

theorem val_comp (z) : (c.comp X).val z = c.val fun g => X *ᵥ z g := by
  change Finsupp.linearCombination A (fun a => z a.1 a.2) (c.comp X) = _
  simp only [Form.comp, Form.val, Finsupp.sum, map_sum, Finsupp.linearCombination_single, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem map_comp : (c.comp X).map f = (c.map f).comp (X.map f) := by
  unfold Form.comp Form.map
  rw [Finsupp.sum_mapRange_index (by simp)]
  simp only [Finsupp.sum, Finsupp.mapRange_finsetSum, Finsupp.mapRange_single, map_mul, Matrix.map_apply]
end

variable {p : ℕ} [Fact p.Prime] {K K' : PField p} [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] K']
  {ι ι' σ Λ Λ' A A' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype σ] [DecidableEq σ]
  [CommRing Λ] [IsCNL Λ] [CommRing Λ'] [IsCNL Λ'] [CommRing A] [IsCNL A] [CommRing A'] [IsCNL A']
  {t : Bool} {j : Unr p →+* Λ} {f : Λ →+* A} {f' : Λ' →+* A'} {r : MatRep K.fixingSubgroup ι Λ} {d : Form K.fixingSubgroup ι A} {T : Λ}

theorem map_max (a : A →+* A') [IsLocalHom a] {n : ℕ} {x} (h : x ∈ maximalIdeal A ^ n) : a x ∈ maximalIdeal A' ^ n :=
  Ideal.le_comap_pow a n (Ideal.pow_right_mono (fun x => map_nonunit a x) n h)

theorem map_jac (a : A →+* A') [IsLocalHom a] {n : ℕ} {x} : x ∈ Ring.jacobson A ^ n → a x ∈ Ring.jacobson A' ^ n := by
  simp only [ringJacobson_eq_maximalIdeal]; exact map_max a

theorem formAt_map (k : FormAt t j f r T d) {r' : MatRep K'.fixingSubgroup ι' Λ'} {t' j' T'} {a : A →+* A'} [IsLocalHom a]
    (F : Form K.fixingSubgroup ι A →ₛₗ[a] Form K'.fixingSubgroup ι' A') (h : ∀ n c, Kills t j f r T n c → ∃ c', Kills t' j' f' r' T' n c' ∧ c'.map f' = F (c.map f)) :
    FormAt t' j' f' r' T' (F d) := fun n =>
  Submodule.mem_comap.1 <| SetLike.le_def.1 (sup_le (Submodule.span_le.2 (by rintro _ ⟨c, m, rfl⟩; exact Submodule.mem_sup_left (Submodule.subset_span (h n c m))))
    (Submodule.smul_le.2 fun x m c _ => by rw [Submodule.mem_comap, F.map_smulₛₗ]; exact Submodule.mem_sup_right (Submodule.smul_mem_smul (map_jac a m) trivial))) (k n)

section
variable (φ : Λ →+* Λ') [IsLocalHom φ] (a : A →+* A') (e : a.comp f = f'.comp φ)
include e

theorem cond_map {G : Type} [Group G] [TopologicalSpace G] {r : MatRep G ι Λ} {c : σ → Form G ι A} (k : IsCond f r c) : IsCond f' (r.map φ) fun i => (c i).map a := by
  have q x : f' (φ x) = a (f x) := (RingHom.congr_fun e x).symm
  have R g : r.map φ g = (r g).map φ := rfl
  refine ⟨fun i v => ?_, ?_⟩
  · induction v using Pi.single_induction with
    | zero => simp [Form.val]
    | add u v x y => simp only [Form.val, Matrix.mulVec_add, add_sub_add_comm, Pi.add_apply, mul_add, Finsupp.sum_add] at x y ⊢; rw [x, y, add_zero]
    | single l x =>
      rw [← zero_mul x, ← a.map_zero, ← k.cycle i (Pi.single l 1), map_val, Form.val, Form.val, Finsupp.sum_mul]
      simp [R, q, mul_assoc, sub_mul, Pi.single_apply, mul_comm x]
  obtain ⟨z, u⟩ := k.indep
  refine ⟨fun l => ⟨fun g => φ ∘ (z l).1 g, fun g h => funext fun i => ?_, .pi fun i => ((z l).2.cont.map (.proj i)).localHom φ, nofun⟩, ?_⟩
  · rw [(z l).2.mul]; exact (φ.map_add _ _).trans (congrArg _ (φ.map_mulVec (r g) _ i))
  · refine (congrArg IsUnit ((a.map_det _).trans (congrArg _ (Matrix.ext fun i l => ?_)))).mp (u.map a)
    simp [Form.on, map_val, Function.comp_def, q]

theorem par_map [IsLocalHom a] (P : IsPar f r T) : IsPar f' (r.map φ) (φ T) := by
  have q x : f' (φ x) = a (f x) := (RingHom.congr_fun e x).symm
  have nu {x} (m : f x ∈ nonunits A) : f' (φ x) ∈ nonunits A' := q x ▸ map_nonunit a _ m
  obtain ⟨χ, ht, co, one, nil, ker, ne⟩ := P
  have s g : φ.toMonoidHom.comp χ g - 1 = φ (χ g - 1) := by simp
  have m g : r.map φ g - φ.toMonoidHom.comp χ g • 1 = φ.mapMatrix (r g - χ g • 1) := by
    rw [map_sub]; exact congrArg _ (by ext; simp [Matrix.one_apply, apply_ite φ])
  refine ⟨φ.toMonoidHom.comp χ, ?_⟩
  simp only [s, m, ← map_pow]
  exact ⟨fun w h => congrArg φ (ht w h), co.localHom φ, fun g => map_nonunit φ _ (one g), fun g i k => nu (nil g i k), fun w x y => nu (ker w x y),
    ne.imp fun w u => ⟨u.1, q _ ▸ u.2.map a⟩⟩

theorem form_map [IsLocalHom a] (k : IsForm t j f r d) : IsForm t (φ.comp j) f' (r.map φ) (d.map a) := by
  have q x : f' (φ x) = a (f x) := (RingHom.congr_fun e x).symm
  have nu {x} (m : f x ∈ nonunits A) : f' (φ x) ∈ nonunits A' := q x ▸ map_nonunit a _ m
  obtain ⟨T, P, k⟩ := k
  refine ⟨φ T, par_map φ a e P, formAt_map k (Finsupp.mapRange.linearMap a.toSemilinearMap) fun n c h => ⟨c.map φ, ?_, Finsupp.ext fun _ => q _⟩⟩
  filter_upwards [h] with k h x cl o z i
  obtain ⟨M, ρ, r0, r1, b⟩ := x.point
  rw [map_map]
  exact h ⟨x.R, x.e.comp φ, ⟨M, ρ, r0, r1, fun n _ m => b n _ (map_max φ m)⟩, x.unr, x.scale⟩ (fun _ m => cl _ (nu m)) (fun y m => o _ (q y ▸ map_jac a m)) z i
end

theorem edge_comp (h : AtEdge f r) (a : A →+* A') [IsLocalHom a] : AtEdge (a.comp f) r := by
  refine ⟨h.cont, map_natCast a p ▸ map_nonunit a _ h.char, ?_, ?_, ?_⟩ <;> simp only [RingHom.comp_apply, mem_nonunits_iff, isUnit_map_iff a]
  exacts [h.scalar, h.finite, h.curve]

theorem exists_wRep_map_eq (h : r.Cont Λ) (x : BanachPoint j T) : ∃ ρ : ContinuousWeilRep K x.R ι, ∀ w, (r (weilToGalois w)).map x.e = ρ w := by
  refine ⟨.comp ⟨r.map x.e, continuous_matrix fun i k => Metric.continuous_iff'.2 fun g ε pos => ?_⟩ weilToGalois, fun _ => rfl⟩
  obtain ⟨M, ρ, r0, r1, b⟩ := x.point
  obtain ⟨n, lt⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1).const_mul M).eventually_lt_const ((mul_zero M).trans_lt pos)).exists
  filter_upwards [cont_pow (h i k) n g] with y m
  have := (b n _ m).trans_lt lt
  rwa [map_sub, ← dist_eq_norm] at this

theorem mem_rankOneForms_of_mem_cocycles {R : Type} [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] {ρ : ContinuousWeilRep K R ι} {r : K.fixingSubgroup → Matrix ι ι R} {z} (h : z ∈ Blk.cocycles r)
    (e : ∀ w, r (weilToGalois w) = ρ w) : (fun w i => algebraMap R (Per p R) (z (weilToGalois w) i)) ∈ Z1 ρ :=
  ⟨continuous_pi fun i => (continuous_algebraMap R (Per p R)).comp ((continuous_apply i).comp (h.1.comp (map_continuous weilToGalois))), fun v w => funext fun i => by
    simp [h.2, e, tw_apply, Matrix.mulVec, dotProduct, Algebra.smul_def]⟩

theorem exists_conj (s : PadicAbsoluteGaloisGroup₂ p) (w : Weil p) : ∃ v, gal v = s⁻¹ * gal w * s ∧ deg v = deg w := by
  obtain ⟨⟨g, n⟩, a, b, e, h⟩ := w
  exact ⟨⟨(s⁻¹ * g * s, n), a, b, e, fun x m => s.injective (by simpa using h (s x) (m.imp fun n k => ⟨k.1, by rw [← map_pow, k.2]⟩))⟩, rfl, rfl⟩

section
variable {φ : K'.fixingSubgroup →* K.fixingSubgroup} {s : PadicAbsoluteGaloisGroup₂ p} (e : ∀ g, (φ g).1 = s⁻¹ * g * s)
include e

theorem cont_conj : Continuous φ := continuous_induced_rng.2 (by simp only [Function.comp_def, e]; fun_prop)

theorem Chr.pull {χ} (h : Chr f r χ) (ch : (p : A) ∈ nonunits A) : Chr f (r.pull φ) (χ.comp φ) := by
  refine ⟨h.cont.comp (cont_conj e), fun _ => h.one _, fun _ => h.nil _, fun w d c => ?_, ?_⟩
  · obtain ⟨v, a, b⟩ := exists_conj s w
    have q := (e (weilToGalois w)).trans a.symm
    have m : gal v ∈ K.fixingSubgroup := q ▸ (φ _).2
    rw [MonoidHom.comp_apply, show φ (weilToGalois w) = weilToGalois ⟨v, m⟩ from Subtype.ext q]
    obtain ⟨ε, hε⟩ : ∃ ε : PadicAbsoluteGaloisGroup₂ p →* ℤ_[p]ˣ, ∀ w, cyc w = ε (gal w) := ⟨(cyclotomicCharacter (PadicAlgCl p) p).comp (MulSemiringAction.toRingAut (PadicAbsoluteGaloisGroup₂ p) _), fun _ => rfl⟩
    exact h.ker _ (b.trans d) (.trans (by simp [hε, a]) c)
  obtain ⟨w, d, u⟩ := h.ne
  obtain ⟨v, a, b⟩ := exists_conj s⁻¹ w
  obtain ⟨N, hN, m : v ^ N ∈ inertia K'⟩ := ((eventually_ne_atTop 0).and_frequently
    ((mapClusterPt_one_atTop_pow (⟨v, mem_inertia.2 ⟨by simp [weil], b.trans d⟩⟩ : inertia (⊥ : PField p))).frequently
    (((isOpen_inertia (K := K')).preimage continuous_subtype_val).mem_nhds (inertia K').one_mem))).exists
  refine ⟨⟨_, m.1⟩, (mem_inertia.1 m).2, ?_⟩
  rw [MonoidHom.comp_apply, show φ (weilToGalois ⟨_, m.1⟩) = weilToGalois w ^ N from Subtype.ext ((e _).trans
    (show s⁻¹ * gal (v ^ N) * s = gal w.1 ^ N by rw [map_pow, a, inv_inv, conj_pow]; group))]
  exact by_contra fun n => one_iff.2 (torsion ch (h.one _) hN (by simpa only [map_pow] using one_iff.1 n)) u

theorem edge_pull (h : AtEdge f r) : AtEdge f (r.pull φ) :=
  let ⟨_, c⟩ := exists_chr h
  have k := c.pull e h.char
  ⟨h.cont.pull (cont_conj e), h.char, ⟨_, k.1, k.2, k.3, k.4, k.5⟩, ((cont_conj e).tendsto' 1 1 φ.map_one).eventually h.finite, h.curve⟩
end

variable [HasQuad K] [HasQuad K']

theorem form_comp {r' : MatRep K.fixingSubgroup ι' Λ} (k : IsForm t j f r d) (co : r'.Cont Λ) (P' : IsPar f r' T) {X : Matrix ι ι' Λ} (e : ∀ g, r g * X = X * r' g) :
    IsForm t j f r' (d.comp (X.map f)) := by
  obtain ⟨T, P, k⟩ := k
  obtain ⟨χ, a, rfl⟩ := par_iff.1 P
  obtain ⟨χ', b, -⟩ := par_iff.1 P'
  refine ⟨_, b.par, ?_⟩
  by_cases z : X.map f = 0
  · intro n; rw [z]; simp [Form.comp]
  rw [comp_eq]
  refine formAt_map k _ fun n c h => ⟨c.comp X, ?_, by rw [map_comp, comp_eq]⟩
  filter_upwards [h.change (T := χ' (weilToGalois (gen K)) - 1) fun u => z (a.eq_zero b (e (weilToGalois (gen K))) (by simpa using u.neg))] with k h x cl o z ⟨m, i⟩
  have q g : X.map x.e * (r' g).map x.e = (r g).map x.e * X.map x.e := by simp only [← Matrix.map_mul, e]
  rw [map_comp, val_comp]
  refine h x cl o _ ⟨⟨continuous_const.matrix_mulVec m.1, fun g h => by simp only [m.2, Matrix.mulVec_add, Matrix.mulVec_mulVec, q]⟩, fun ρ u => ?_⟩
  obtain ⟨ρ', v⟩ := exists_wRep_map_eq co x
  have P : IsPeriod ((X.map x.e).map (algebraMap _ (Per p x.R))) ρ' ρ := fun w i k => by
    simpa [← u, ← v, Matrix.mul_apply, Algebra.smul_def, mul_comm] using congrArg (fun A => algebraMap x.R (Per p x.R) (A i k)) (q (weilToGalois w))
  have := P.mul_pos (i ρ' v)
  rw [ofGal, P.mul_cls (mem_rankOneForms_of_mem_cocycles m v)] at this
  simp only [ofGal, RingHom.map_mulVec]; exact this

theorem form_push {φ : K'.fixingSubgroup →* K.fixingSubgroup} {s : Weil p} {d} (k : IsForm (t ^^ (deg s).bodd) j f (r.pull φ) d)
    (h : AtEdge f r) (e : ∀ g, (φ g).1 = (gal s)⁻¹ * g * gal s) : IsForm t j f r (Form.push φ d) := by
  obtain ⟨χ, a⟩ := exists_chr h
  have cm (w : weil K') : s⁻¹ * w * s ∈ weil K := (congrArg (· ∈ K.fixingSubgroup) (e (weilToGalois w))).mp (φ _).2
  have eq w : φ (weilToGalois w) = weilToGalois ⟨_, cm w⟩ := Subtype.ext (e _)
  obtain ⟨i, hi⟩ := StrictBoundaryNorm.exists_emb cm
  have tower {L M : Type} [Field L] [Field M] [Algebra ℚ_[p] L] [Algebra ℚ_[p] M] (j : L →ₐ[ℚ_[p]] M) : ∃ N,
      Module.finrank ℚ_[p] L * N = Module.finrank ℚ_[p] M ∧ @Algebra.norm L M _ _ j.toAlgebra (p + 1) = (p + 1) ^ N := by
    algebraize [j.toRingHom]
    exact ⟨_, Module.finrank_mul_finrank _ L M, StrictBoundaryNorm.norm_natCast L M p⟩
  obtain ⟨N, hN, g⟩ := tower i
  obtain ⟨q, hq, sc⟩ := StrictBoundaryNorm.scale_pow p (right_ne_zero_of_mul (hN.trans_ne Module.finrank_pos.ne'))
  replace k := (a.pull e h.char).par.formAt k
  rw [MonoidHom.comp_apply, eq, recip_congr a.cont (w := gen K ^ N) (by rw [recip_conj hi, map_pow, recip_gen, recip_gen]; exact Units.ext g), map_pow, map_pow] at k
  refine ⟨_, a.par, ?_⟩
  generalize χ (weilToGalois (gen K)) = y at k
  refine formAt_map k (Finsupp.lmapDomain A A (Prod.map φ id)) fun n c ki => ⟨c.push φ, ?_, map_push ..⟩
  obtain ⟨l, ki⟩ := Eventually.exists ki
  filter_upwards [eventually_ge_atTop q, eventually_ge_atTop (q * l)] with k k₁ k₂ x cl o z ⟨m, i⟩
  have := Coef.complete p (R := x.R)
  have := Coef.ultra p (R := x.R)
  have le {l} (b : l ≤ k) a m := (cl a m).trans (pow_le_pow_of_le_one (norm_nonneg _) x.scale.lt.le b)
  obtain ⟨sc, nm⟩ : IsScale (x.e (y ^ N - 1)) ∧ ‖x.e (y ^ N - 1)‖ = ‖x.e (y - 1)‖ ^ q := by
    simpa using sc (x := x.e y) (by simpa using x.scale) (by simpa using le k₁ p (by simpa using h.char))
  rw [map_push, val_push]
  refine ki ⟨x.R, x.e, x.point, x.unr, sc⟩ (fun a m => (le k₂ a m).trans (by rw [pow_mul, ← nm])) o (fun g => z (φ g))
    ⟨⟨m.1.comp (cont_conj e), fun g h => (congrArg z (φ.map_mul g h)).trans (m.2 _ _)⟩, fun (ρ' : ContinuousWeilRep K' x.R ι) v => ?_⟩
  change ofGal ρ' _ ∈ pos ρ' (centre p _ ‖x.e (y ^ N - 1)‖) _
  obtain ⟨ρ, u⟩ := exists_wRep_map_eq h.cont x
  have C : Conj s ρ ρ' := ⟨cm, fun w => by rw [← u, ← eq]; exact v w⟩
  have b := C.pull_pos (i ρ u)
  rw [ofGal, C.pull_cls (mem_rankOneForms_of_mem_cocycles m u)] at b
  rw [nm, StrictBoundaryNorm.centre_pow, ← hN, Nat.cast_mul, mul_right_comm, norm_mul, mul_assoc, hq, mul_one]
  simpa only [ofGal, BanachPoint.ctr, eq, Pi.smul_def, smul_algebraMap] using b

end ArtinAllFields.EF.MC.CohomologyPosition.Fn
