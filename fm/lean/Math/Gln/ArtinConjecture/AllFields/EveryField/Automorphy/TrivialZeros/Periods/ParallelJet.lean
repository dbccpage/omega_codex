import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.Periods.ConjugateField
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Basic
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Determinant.Edge
import Gln.ArtinConjecture.AllFields.GaloisPoints.DemushkinPresentation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.ContinuousCocycles
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.FarTwistPeriods
open ArtinSoluble Gal RankInduction₂ Filter Topology
open ArtinSoluble.L (PField Chars Emb cmType)
open ArtinSoluble.L.Blk (weilToGalois recip)
open scoped Classical Matrix TensorProduct MC An ArtinSoluble.L.Blk.GalAux ArtinSoluble.L.Blk.Sen
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {C : Companions₂.CompleteFieldOverPadicComplex p} [CharZero C] [Algebra O C]
  {N : Num O C} {k : Kind O D} {u : DistinguishedWildPrimes D} {n : ℕ} {R : ArtinLocalAlgebra N.E.κ} {B : Bases O A}

variable (u) in
theorem exists_place : ∃ (v : D.B.PrimesAboveP D.K.K) (e : v.K.fixingSubgroup ≃ₜ* Dec u.1.1) (γ : D.K.G),
    γ.1 • D.B.place v.emb = u.1.1.place ∧ ∀ s, (e s).1 = γ * D.B.loc D.K.K v.emb s * γ⁻¹ := by
  obtain ⟨g, -, hg⟩ := D.B.exists_place (D.V_subset u.2)
  obtain ⟨γ, m, h⟩ := D.B.pr_eq_iff_place_mem_prime.1 (D.B.pr D.K.K g).prime_of_embedding_eq
  rw [hg] at h
  generalize D.B.pr D.K.K g = v at h
  lift γ to D.K.G using m
  have mem (x : D.K.G) : x ∈ Dec u.1.1 ↔ ∃ s, D.B.dec v.emb s = γ.1⁻¹ * x.1 * γ.1 := by rw [← D.B.mem_D, ← Place.mem_D_smul, h]; rfl
  let f : v.K.fixingSubgroup →* Dec u.1.1 := .mk' (fun s => ⟨γ * D.B.loc D.K.K v.emb s * γ⁻¹, (mem _).2 ⟨s, by
    show _ = γ.1⁻¹ * (γ.1 * D.B.dec v.emb s * γ.1⁻¹) * γ.1; group⟩⟩) (by simp)
  have c : Continuous f := Continuous.subtype_mk (by fun_prop) _
  have b : Function.Bijective f := by
    refine ⟨fun s t e => Subtype.ext (D.B.dec_injective v.emb (congrArg Subtype.val (mul_left_cancel (a := γ) (mul_right_cancel (b := γ⁻¹) (congrArg Subtype.val e))))), fun x => ?_⟩
    obtain ⟨s, e⟩ := (mem x).1 x.2
    refine ⟨⟨s, (D.B.fixingSubgroup_fld D.K.K v.emb).ge (show D.B.dec v.emb s ∈ D.K.G from e ▸ (γ⁻¹ * x.1 * γ).2)⟩, Subtype.ext (Subtype.ext ?_)⟩
    show γ.1 * D.B.dec v.emb s * γ.1⁻¹ = _; rw [e]; group
  exact ⟨v, ⟨.ofBijective f b, c, Continuous.continuous_symm_of_equiv_compact_to_t2 (f := .ofBijective f b) c⟩, γ, h, fun _ => rfl⟩

theorem six_le (v : D.B.PrimesAboveP D.K.K) : 6 ≤ Module.finrank ℚ_[p] v.K := by
  refine le_trans ?_ ((D.le_locDeg D.L_le_K D.K_le_F (D.B.place_mem v.emb)).trans D.B.finrank_fld.ge)
  have : 0 < (3 * D.N) ^ 4 := Nat.pow_pos (Nat.mul_pos three_pos (Nat.succ_pos _))
  omega

variable (C) in
theorem exists_eps {v : D.B.PrimesAboveP D.K.K} (𝒯 : Companions₂.Torus v.K) : ∃ ε : Chars 𝒯.G C, ∀ u, ε (𝒯.S.π u) = algebraMap _ C (L.Blk.mono 1 u * L.Blk.absK u) := by
  have : Fact (7 ≤ p) := ⟨D.B.seven_le⟩
  obtain ⟨l, h⟩ := L.BaseAux.descend 𝒯.π 𝒯.onto ⟨MC.fixingCyclotomicCharacter, (cyclotomicCharacter.continuous p ℚ_[p] (PadicAlgCl p)).comp continuous_subtype_val⟩ fun g e =>
    (MC.Det.ε_loc v g).symm.trans (MC.Det.eps_eq_one_of_ulog_eq_one (by rw [MC.Det.ε_loc, ← 𝒯.d_π, e, map_one]))
  refine ⟨.comp ⟨Units.map ((algebraMap ℚ_[p] C).comp PadicInt.Coe.ringHom).toMonoidHom,
    Continuous.units_map _ ((continuous_algebraMap ℚ_[p] C).comp continuous_subtype_val)⟩ l, L.Blk.recip_surjective.forall.2 fun s => ?_⟩
  show algebraMap ℚ_[p] C ((l (𝒯.S.π (recip s))).1 : ℚ_[p]) = _
  rw [𝒯.π_recip, eps_eq, show l (𝒯.π (weilToGalois s)) = L.Blk.cyc s.1 from h _]; rfl

theorem cont_mul {Λ R T : Type} [CommRing Λ] [CommRing R] [Algebra Λ R] [TopologicalSpace T] {f g : T → R} : IsCont Λ f → IsCont Λ g → IsCont Λ fun t => f t * g t := by
  rintro ⟨M, a, b, c⟩ ⟨M', a', b', c'⟩
  have key {I : Ideal Λ} {M M' : Submodule Λ R} {x y} (h : x ∈ I • M) (k : y ∈ M') : x * y ∈ I • (M * M') :=
    Submodule.smul_induction_on (p := (· * y ∈ I • (M * M'))) h (fun r hr x hx => (smul_mul_assoc r x y).symm ▸ Submodule.smul_mem_smul hr (Submodule.mul_mem_mul hx k))
      fun x z h k => (add_mul x z y).symm ▸ add_mem h k
  refine ⟨M * M', a.mul a', fun t => Submodule.mul_mem_mul (b t) (b' t), fun n t => ((c n t).and (c' n t)).mono fun s h => ?_⟩
  rw [show f s * g s - f t * g t = (f s - f t) * g s + (g s - g t) * f t by ring]
  exact add_mem (key h.1 (b' s)) (by rw [mul_comm M]; exact key h.2 (b t))

variable (σ : Site k u) (P : Pt S N B)

theorem exists_desc {Λ R : Type} [CommRing Λ] [CommRing R] [Algebra Λ R] (f : Dec u.1.1 →* R) (c : IsCont Λ f) (tors : ∀ g : Dec u.1.1, ↑g ∈ Tors u.1.1 → f g = 1) :
    ∃ η : σ.𝒯.G →* R, IsCont Λ η ∧ ∀ s, η (σ.𝒯.π s) = f (σ.e s) := by
  obtain ⟨b⟩ := nonempty_locBasis D.f1 u.1.2
  obtain ⟨η, h⟩ : ∃ η : σ.𝒯.G →* R, ∀ s, η (σ.𝒯.π s) = f (σ.e s) :=
    ⟨(Units.coeHom R).comp (σ.𝒯.π.toMonoidHom.liftOfSurjective σ.𝒯.onto ⟨(f.comp σ.e.toMonoidHom).toHomUnits, fun s e =>
      Units.ext (tors _ ((b.tors _).2 fun i => σ.𝒯.ker s e ((b.l i).comp ⟨σ.e.toMonoidHom, map_continuous σ.e⟩)))⟩),
      fun s => congrArg Units.val (σ.𝒯.π.toMonoidHom.liftOfRightInverse_comp_apply _ _ _ s)⟩
  obtain ⟨M, fg, mem, c⟩ := c
  have op := (MonoidHom.isOpenQuotientMap_of_isQuotientMap (φ := σ.𝒯.π) (.of_surjective_continuous σ.𝒯.onto (map_continuous _))).isOpenMap
  exact ⟨η, ⟨M, fg, σ.𝒯.onto.forall.2 fun s => h s ▸ mem _, fun n => σ.𝒯.onto.forall.2 fun s => Eventually.filter_mono (op.nhds_le s) (by
    simpa only [eventually_map, h] using ((map_continuous σ.e).tendsto s).eventually (c n _))⟩, h⟩

include P in
theorem cts {T : Type} [TopologicalSpace T] {f : T → R} (c : IsCont N.E.Λ f) : IsCts C f := fun l => by
  have pt : L.IsPoint (algebraMap N.E.Λ N.E.κ) := RingHom.ext (f := P.ι.comp (algebraMap N.Λ _)) (g := algebraMap N.E.Λ N.E.κ) P.ι_eq ▸ P.point.comp (algebraMap N.Λ _)
  exact L.Crys.continuous_of_isCont pt (c.map (Y := C) ⟨l.toAddHom, fun a x => l.map_smul a.1 x⟩)

variable (u) in
theorem flag (g : Dec u.1.1) (i : Fin (2 * D.b + 1)) : (∀ j, Out (up u.1.1) i j → P.a (((uP O D Empty _).c u g).y i j) = 0) ∧
    P.a (((uP O D Empty _).c u g).y i i) = P.a ((uP O D Empty _).δ u g i) ∧
    (g.1.1 ∈ u.1.1.place.I → P.a ((uP O D Empty _).δ u g i) = epow O g.1 (if up u.1.1 then D.h i else -D.h i)) := by
  have e := Pl.map_hom (O := O) (Pl.sub_mem (c := 0) (k := 2 * D.b) (Pl.uP_mem' (O := O) (D := D) (J := Empty) (n := 2 * D.b + 2 * D.b + 1)) (by omega))
  have c (j) : P.a (((uP O D Empty _).c u g).y i j) = P.z (((uP O D Empty _).c u g).y (sh 0 i) (sh 0 j)) := congrArg (fun Q => P.z ((Q.c u g).y i j)) e
  have d : P.a ((uP O D Empty _).δ u g i) = P.z ((uP O D Empty _).δ u g (sh 0 i)) := congrArg (fun Q => P.z (Q.δ u g i)) e
  have z {r} (h : (Bases.zCond D 0 (2 * D.b) 0).Eqn O (uP O D Empty _).toLoc r) : P.z r = 0 := P.flag (Ideal.mem_sup_right (Ideal.subset_span h))
  have v (j : Fin (2 * D.b + 1)) : (sh (n := 2 * D.b + 2 * D.b + 1) 0 j).1 = j := by rw [sh, zero_add]; exact Nat.mod_eq_of_lt (by omega)
  simp only [c, d]
  refine ⟨fun j o => z (.tri u.1 g _ _ (by simpa only [Out, Fin.lt_def, v] using o)), sub_eq_zero.1 ((map_sub ..).symm.trans (z (.chr u.1 g _))), fun m => ?_⟩
  refine (sub_eq_zero.1 ((map_sub ..).symm.trans (z (.wt u.1 g (sh 0 i) (if up u.1.1 then D.h i else -D.h i) ?_ m)))).trans (P.z.commutes _)
  rw [v]
  refine (if_pos ⟨u.2, Nat.zero_le _, by rw [zero_add]; exact i.2⟩).trans ?_
  split_ifs <;> simp [Const.h]

theorem t_ne (j : Fin (2 * D.b)) : P.a ((uP O D Empty _).t j) ≠ 0 := by
  have e := Pl.map_hom (O := O) (Pl.sub_mem (c := 0) (k := 2 * D.b) (Pl.uP_mem' (O := O) (D := D) (J := Empty) (n := 2 * D.b + 2 * D.b + 1)) (by omega))
  rw [show P.a ((uP O D Empty _).t j) = P.z (blockParameter₂ 0 _ (uP O D Empty _).t j) from congrArg (fun Q => P.z (Q.t j)) e, blockParameter₂, dif_pos (by omega)]
  exact P.t _ (by simpa using j.2.ne)

def flip {R : Type} [CommRing R] (t : Fin n → R) (b : Bool) (y : Mat n R) : Mat n R := .of fun i j => (if b then wt t i j else wt t j i) * y i j

theorem exists_flip {R : Type} [CommRing R] {t : Fin n → R} (h : ∀ j, IsUnit (t j)) : ∀ b, ∃ Q : (Mat n R)ˣ, ∀ y, SemiconjBy Q.1 (toMat t y) (flip t b y)
  | true => ⟨1, fun _ => .one_left _⟩
  | false => by
    obtain ⟨Q, e⟩ : IsUnit (Matrix.diagonal fun i => wt t i 0) :=
      Matrix.isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => IsUnit.prod_univ_iff.2 fun j => by split_ifs <;> simp [h])
    refine ⟨Q⁻¹, fun y => .units_inv_symm_left (Matrix.ext fun i j => ?_)⟩
    have : wt t i 0 * wt t j i = wt t i j * wt t j 0 := by
      have := Fin.val_zero (n + 1); simp only [wt, ← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ => by split_ifs <;> first | omega | simp
    simp only [e, Matrix.diagonal_mul, Matrix.mul_diagonal, flip, toMat_apply, Matrix.of_apply, Bool.false_eq_true, if_false]; linear_combination y i j * this

theorem site_dec : ∃ g, D.B.place g = u.1.1.place ∧ ∀ s, (σ.e s).1.1 = D.B.dec g s := σ.conj.elim fun γ h =>
  ⟨σ.v.emb * γ.1⁻¹, by rw [D.B.place_mul, inv_inv, h.1], fun s => by
    rw [h.2]; show γ.1 * (σ.v.emb⁻¹ * D.B.dec₀ s * σ.v.emb) * γ.1⁻¹ = (σ.v.emb * γ.1⁻¹)⁻¹ * D.B.dec₀ s * (σ.v.emb * γ.1⁻¹); group⟩

theorem chr_wt (ok : Ok C k) (j) {s : L.Blk.weil σ.v.K} (h : L.Blk.deg s.1 = 0) :
    (P.a (σ.chr j (weilToGalois s)) : C) = algebraMap _ C (L.Blk.mono (fun _ => -D.h j) (recip s)) := by
  obtain ⟨g, pl, e⟩ := site_dec σ
  have m : (σ.e (weilToGalois s)).1.1 ∈ u.1.1.place.I := by rw [e, ← pl, D.B.dec_mem_I, ← L.Blk.exists_weil_iff]; exact ⟨s.1, rfl, h⟩
  have ε : D.K.ε (σ.e (weilToGalois s)).1 = L.Blk.cyc s.1 := (congrArg (eps p) (e _)).trans D.B.eps_dec
  have : P.a (σ.chr j (weilToGalois s)) = epow O (σ.e (weilToGalois s)).1 (-D.h j) := by
    rw [Site.chr, (flag u P _ j).2.2 (by split_ifs <;> simpa using m), σ.side]; split_ifs <;> simp [epow]
  rw [this, epow, ε]; exact inertia_pow ((algebraMap O C).comp (padicIntHom p O)) (fun _ => ok.le _) h _

include P in
theorem exists_def (a : σ.𝒯.G →* R) (ca : IsCont N.E.Λ a) (f : σ.v.K.fixingSubgroup →* Mat n R) (c : ∀ i j, IsCont N.E.Λ (f · i j)) :
    ∃ E : Def σ.v.K C R (Fin (n + 1)), E.r = R.r ∧ ∀ s, E.U s = a (σ.𝒯.π s) • k.rep f s := by
  refine ⟨⟨⟨⟨fun s => a (σ.𝒯.π s) • k.rep f s, by simp [Kind.rep]⟩, fun s t => ?_⟩, fun i j => cts P (cont_mul (g := (k.rep f · i j)) (ca.comp (map_continuous σ.𝒯.π)) ?_), R.r⟩,
    rfl, fun _ => rfl⟩
  · simp only [smul_mul_smul_comm, Kind.rep]; split_ifs <;> simp
  simp only [Kind.rep]; split_ifs
  exacts [(c j i).comp continuous_inv, c i j]

variable {P} in
theorem exists_data {x : Tay N.E _ R} (pt : x.pt = P.a) (sol : plainSolutionIdeal O 0 D.F S ≤ x.ker) (i : Fin (2 * D.b + 1)) :
    ∃ (η : _) (E E' : Def σ.v.K C R (Fin (2 * D.b + 1))) (ξ : Fin (2 * D.b + 1) → Chars σ.𝒯.G C) (J : (Mat (2 * D.b) R)ˣ), IsJet σ P i x η ∧ E.r = R.r ∧ E'.r = R.r ∧
      ⇑E'.U = σ.rep x η ∧ (∀ g, SemiconjBy J.1 (E'.U g) ((ξ i (σ.𝒯.π g) : C) • E.U g)) ∧ (∀ g i j, i < j → E.V g i j = 0) ∧
      (∀ j g, (ξ j (σ.𝒯.π g) : C) = P.a (σ.chr j g)) ∧ (∀ g j, E.V g j j = ξ j (σ.𝒯.π g) / ξ i (σ.𝒯.π g)) ∧
      ∀ π : LocalGroupEmbedding u, HasPeriod C E.U → HasPeriod C fun s => π.δ (x.sol.block D 0) s i • (π.U (x.sol.block D 0) s⁻¹)ᵀ := by
  have := N.fin
  have := local_of_finite x.pt
  have s := (Std.jet_iff ⟨isAssociativeExponents_zero, .inr rfl⟩ x).1 sol
  have res (a) : R.r (x.f a) = (P.a a : C) := by rw [x.res, pt]; rfl
  have (j : Fin (2 * D.b + 1)) : ∃ δ : σ.𝒯.G →* R, IsCont N.E.Λ δ ∧ ∀ s, δ (σ.𝒯.π s) = x.f (σ.chr j s) := by
    have un : IsUnit (x.sol.δ u 1 j) := .map x.f <| IsLocalRing.isUnit_of_mem_nonunits_one_sub_self _ <|
      (IsLocalRing.mem_maximalIdeal _).1 (sub_mem_comm_iff.1 (Pl.uP_mem' (O := O) (J := Empty) (.inl (.loc (.par (.δ u.1 1 j))))))
    obtain ⟨δ, c, e⟩ := exists_desc σ ⟨⟨(x.sol.δ u · j), un.mul_eq_left.1 (by rw [← s.δ_mul, mul_one])⟩, (s.δ_mul u · · j)⟩ (s.δ_cont u j) fun g => s.δ_tors u g j
    simp only [Site.chr]; split_ifs
    exacts [⟨δ.comp invMonoidHom, c.comp continuous_inv, fun s => (congrArg δ (map_inv σ.𝒯.π s).symm).trans (e _)⟩, ⟨δ, c, e⟩]
  choose δ cδ hδ using this
  obtain ⟨ξ, hξ⟩ : ∃ ξ : _ → Chars σ.𝒯.G C, ∀ j g, (ξ j g : C) = R.r (δ j g) :=
    ⟨fun j => .ofHom (R.r.toMonoidHom.comp (δ j)) (cts P (cδ j) R.r.toLinearMap), fun _ _ => rfl⟩
  obtain ⟨η, cη, hη⟩ : ∃ η : σ.𝒯.G →* R, IsCont N.E.Λ η ∧ ∀ g, η g = algebraMap N.E.κ R (R.r (δ i g)) * δ i g⁻¹ :=
    let r := ((Algebra.ofId N.E.κ R).comp R.r).restrictScalars N.E.Λ
    ⟨r.toMonoidHom.comp (δ i) * (δ i).comp invMonoidHom, cont_mul ((cδ i).map r.toLinearMap) ((cδ i).comp continuous_inv), fun _ => rfl⟩
  obtain ⟨c₀, h₀⟩ : ∃ c : σ.v.K.fixingSubgroup →* Mat _ R, ⇑c = fun g => toMat x.sol.t (x.sol.c u (σ.e g)).y :=
    ⟨⟨⟨fun g => toMat x.sol.t (x.sol.c u (σ.e g)).y, by simp only [map_one, s.c_one, toMat_one]⟩, fun _ _ => by simp only [map_mul, s.c_mul, dmul_zero_exp_eq_omul, toMat_orderMul]⟩, rfl⟩
  obtain ⟨Q, hQ⟩ := exists_flip (t := x.sol.t) (fun j => Lat.unit_iff_r.2 fun z => t_ne P j (Subtype.ext ((res _).symm.trans z))) k.dual
  obtain ⟨c, hc⟩ : ∃ c : σ.v.K.fixingSubgroup →* Mat _ R, ⇑c = fun g => flip x.sol.t k.dual (x.sol.c u (σ.e g)).y :=
    ⟨⟨⟨fun g => Q.1 * c₀ g * Q⁻¹.1, by simp only [map_one, mul_one, Units.mul_inv]⟩, fun _ _ => by simp only [map_mul, mul_assoc, Units.inv_mul_cancel_left]⟩,
      funext fun g => Q.mul_inv_eq_iff_eq_mul.2 (by rw [h₀]; exact hQ _)⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : D.K.G →* Mat _ R, ∀ g, ρ g = toMat x.sol.t (x.sol.r g) :=
    ⟨⟨⟨fun g => toMat x.sol.t (x.sol.r g), by simp only [OneMemClass.coe_one, s.junk 1 (.inr (.inl rfl)), toMat_one]⟩, fun g h => by
      simp only [Subgroup.coe_mul, s.mul _ (D.K_le_F g.2) _ (D.K_le_F h.2), Pl.mul, LocalAtP.star, if_pos (D.k_le_E (D.K_le_k g.2)), dmul_zero_exp_eq_omul, toMat_orderMul]⟩, fun _ => rfl⟩
  obtain ⟨E, r, hE⟩ := exists_def σ P ((δ i).comp invMonoidHom) ((cδ i).comp continuous_inv) c fun a b => by
    rw [hc]; exact cont_mul (.const _) ((s.c_cont u a b).comp (map_continuous σ.e))
  obtain ⟨f, hf⟩ : ∃ f : σ.v.K.fixingSubgroup →* Mat _ R, ∀ g, f g = ρ (D.B.loc D.K.K σ.v.emb g) := ⟨ρ.comp (D.B.loc D.K.K σ.v.emb).toMonoidHom, fun _ => rfl⟩
  obtain ⟨E', r', hE'⟩ := exists_def σ P η cη f fun a b => by
    have := (s.cont a b).comp (f := fun g => ⟨(D.B.loc D.K.K σ.v.emb g).1, D.K_le_F (D.B.loc D.K.K σ.v.emb g).2⟩)
      ((map_continuous (D.B.loc D.K.K σ.v.emb)).subtype_val.subtype_mk _)
    replace := cont_mul (.const (wt x.sol.t a b)) this
    simp only [hf, hρ, toMat_apply]; exact this
  obtain ⟨J, hJ⟩ : ∃ J : (Mat (2 * D.b) R)ˣ, ∀ g, SemiconjBy J.1 (k.rep f g) (k.rep c g) := by
    obtain ⟨z, e⟩ : IsScaledMulUnit 0 x.sol.t x.sol.l (x.sol.j u).y := ((isAssociativeExponents_zero.units Pl.uP_mem').map x.f.toRingHom).j u
    rw [dmul_zero_exp_eq_omul] at e
    obtain ⟨j, hj⟩ : IsUnit (toMat x.sol.t (x.sol.j u).y) := .of_mul_eq_one (toMat x.sol.t z) (by rw [← toMat_orderMul, e, toMat_one])
    obtain ⟨γ, -, h⟩ := σ.conj
    obtain ⟨J, hJ⟩ : ∃ J : (Mat (2 * D.b) R)ˣ, ∀ g, SemiconjBy J.1 (f g) (c g) := by
      refine ⟨Q * (j⁻¹ * ρ.toHomUnits γ), fun g => SemiconjBy.mul_left (y := c₀ g) (by rw [h₀, hc]; exact hQ _) <|
        SemiconjBy.mul_left (y := ρ (σ.e g)) (.units_inv_symm_left (a := j) ?_) ?_⟩
      · simpa only [SemiconjBy, hj, h₀, hρ, Pl.mul, dmul_zero_exp_eq_omul, toMat_orderMul] using congrArg (toMat x.sol.t) (s.frame u (σ.e g)).symm
      rw [hf, h]; exact (SemiconjBy.conj_mk γ _).map ρ
    simp only [Kind.rep]; split_ifs
    · exact ⟨((Matrix.isUnit_transpose _).2 J⁻¹.isUnit).unit, fun g => by
        simp only [SemiconjBy, IsUnit.unit_spec, ← Matrix.transpose_mul, (hJ g⁻¹).units_inv_symm_left.eq]⟩
    exact ⟨J, hJ⟩
  have V (g a b) : E.V g a b = R.r (k.rep c g a b) / ξ i (σ.𝒯.π g) := by
    show E.r (E.U g a b) = _
    rw [r, hE, div_eq_inv_mul, ← Units.val_inv_eq_inv_val, ← map_inv, hξ]; exact map_mul R.r _ _
  have tri (g a b) (o : Out (up u.1.1) a b) : R.r (c g a b) = 0 := by
    simp only [hc, flip, Matrix.of_apply, map_mul]; exact mul_eq_zero_of_right _ ((res _).trans (congrArg Subtype.val ((flag u P _ a).1 b o)))
  have dg (g a) : R.r (c g a a) = (P.a ((uP O D Empty _).δ u (σ.e g) a) : C) := by
    simp only [hc, flip, Matrix.of_apply, ite_self, wt_self, one_mul]; exact (res _).trans (congrArg Subtype.val (flag u P _ a).2.1)
  refine ⟨η, E, E', ξ, J, ⟨pt, sol, cη, fun g => ?_⟩, r, r', funext fun g => ?_, fun g => ?_, fun g a b lt => ?_, fun j g => by rw [hξ, hδ, res], fun g j => ?_, fun π per => ?_⟩
  · rw [hη, ← hδ, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one, hδ, x.res]; rfl
  · simp only [hE', Site.rep, Kind.rep, hf, hρ, Sol.mat, s.x, map_inv]
  · rw [hE, hE', ← smul_assoc, hη, hξ, ← Algebra.smul_def]; exact (hJ g).smul_right _
  · rw [V, Kind.rep, div_eq_zero_iff]; left; split_ifs with h
    exacts [tri _ b a (by rwa [Out, σ.side, if_pos h]), tri _ a b (by rwa [Out, σ.side, if_neg h])]
  · rw [V, hξ j, hδ, res, Site.chr, ← dg, Kind.rep]; split_ifs <;> rfl
  obtain ⟨g, pl, e⟩ := site_dec σ
  obtain ⟨a, rfl⟩ := D.B.place_eq_iff.1 (pl.trans π.place.symm)
  refine (congrArg (HasPeriod C) (funext fun s => ?_)).mp (period_conj per (φ := fun s => σ.e.symm (π.e s)) a fun s => D.B.dec_injective (D.B.dec₀ a * π.g) ?_)
  · have a : sh (n := 2 * D.b) (k := 2 * D.b) 0 = id := by ext; simp [sh]
    have b : blockParameter₂ 0 (2 * D.b) x.sol.t = x.sol.t := by ext; simp [blockParameter₂]
    rw [hE, MonoidHom.comp_apply, invMonoidHom_apply, ← map_inv, hδ]
    simp only [Site.chr, Kind.rep, LocalGroupEmbedding.δ, LocalGroupEmbedding.U, Loc.block, σ.side, hc, a, b, flip]
    ext; split_ifs <;> simp [toMat_apply]
  rw [← e, σ.e.apply_symm_apply, π.eq]
  show π.g⁻¹ * D.B.dec₀ s * π.g = (D.B.dec₀ a * π.g)⁻¹ * D.B.dec₀ (a * s * a⁻¹) * (D.B.dec₀ a * π.g)
  simp only [map_mul, map_inv]; group

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.FarTwistPeriods
