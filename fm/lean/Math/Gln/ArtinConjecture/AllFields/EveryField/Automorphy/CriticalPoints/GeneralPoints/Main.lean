import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.GeneralPoints.CornerEntry
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.GeneralPoints.FieldOfDefinition
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.GeneralPoints.Fibre
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Statement
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.CriticalPoints₂.Pn
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ IsLocalRing Function Filter
open RankInduction₂.Rep (loc_co_map loc_co_of loc_map_of)
open EveryFieldAutomorphy (IntegerSubring₂)
open scoped ArtinAllFields.EF.MC.ThinLocus
variable {p n : ℕ} [Fact p.Prime] {O R C σ : Type} [CommRing O] [IsScal p O] [CommRing R] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {Z : Set ℕ}

theorem co_line (t) (y c : Lo.TriangularComponentFamily D n R) (a) : ∃ d, ∀ x : R, (Lo.flag t (Lo.par y)).co a + x * d = (Lo.flag t (Lo.par fun v g => y v g + x • c v g)).co a := by
  have k (v g i j) (r x : R) : Lo.par y v g i j - r + x * Lo.par c v g i j = Lo.par (fun v g => y v g + x • c v g) v g i j - r := by
    unfold Lo.par; split <;> exact sub_add_eq_add_sub ..
  have z (r : R) : ∃ d, ∀ x, r + x * d = r := ⟨0, by simp⟩
  obtain (_ | ⟨v, g, i⟩) | _ | ⟨v, g, ⟨i, j⟩ | _⟩ := a
  exacts [z _, ⟨_, k v g i i _⟩, z _, ⟨_, k v g i j _⟩, z _]

theorem ker_le [Algebra O R] [IsDomain R] [CharZero R] {τ : Type} {I : Ideal (Ser O σ)} {I₀ : Ideal (Ser ℤ_[p] σ)} {Φ} (c : Cuts I Φ) (c₀ : Cuts I₀ Φ) {v : Ser O σ →ₐ[O] R}
    (alg : IsAlg (RingHom.ker v)) (le : I ≤ RingHom.ker v) {f : Ser O σ →ₐ[O] Ser O τ} (r : Ser ℤ_[p] σ →ₐ[ℤ_[p]] Ser ℤ_[p] τ) (X : ∀ i, f (Ser.X O i) = inc O (r (Ser.X _ i)))
    {P Q : Ideal (Ser O τ)} (q : Q.IsPrime) (cnl : IsCNL (_ ⧸ Q)) (co : P.comap f = RingHom.ker v) (h : P.comap (inc O) ≤ Q.comap (inc O)) (l : Q ≤ P) :
    RingHom.ker v ≤ Q.comap f := by
  obtain ⟨V, _, _, _, _, π, s, rfl⟩ := exists_quot O q cnl
  have := IsLocalHom.of_surjective π.toRingHom s
  have : IsLocalHom f.toRingHom := ⟨(Ser.isLocalHom_ser f).1⟩
  have e : ∀ x, π (f (inc O x)) = π (inc O (r x)) :=
    MC.ThinLocus.ser_ext ((π.toRingHom.comp f.toRingHom).comp (inc O)) (π.toRingHom.comp ((inc O).comp r.toRingHom)) (by simp) (by simp [X])
  have k : (RingHom.ker v).comap (inc O) ≤ ((RingHom.ker π).comap f).comap (inc O) := fun x m =>
    (e x).trans (h (x := r x) ((P.sub_mem_iff_right (Ideal.mem_comap.1 (co.ge m))).1 (l ((RingHom.sub_mem_ker_iff π).2 (e x)))))
  exact IsAlg.le (fun i => (alg i).mono k) (q.comap f) (c.quot (q.comap f) ((c.le_iff c₀ (π.toRingHom.comp f.toRingHom)).2 ((c.le_comap c₀ (RingHom.ker_isPrime v) le).trans k)))
    v.toRingHom (NeZero.ne _) ((Ideal.comap_mono l).trans co.le)

def whole (P : Loc D.K (2 * D.b) R) : RankInduction₂.Blk D R := ⟨P.w, fun v => P.δ v, fun v g => (P.c v g).y⟩

theorem map_block [Algebra O R] {P : Loc D.K (2 * D.b) (Ser O σ)} (m : ∀ a, P.co a ∈ maximalIdeal _) (f : Ser O σ →ₐ[O] R) (l : (cz D Z).ideal O P ≤ RingHom.ker f) :
    (uB O D).map (f.comp ((P.block D 0).hom O)) = whole (P.map f) := by
  refine (congrArg (RankInduction₂.Blk.map f) (RankInduction₂.Blk.map_hom (O := O) (RankInduction₂.Rep.block_mem D m (zero_add _).le))).trans ?_
  have s : (sh 0 : Fin (2 * D.b + 1) → _) = id := funext fun i => Fin.ext ((FlaggedLoci.sh_val _ (zero_add _).le).trans (zero_add _))
  have k (t) (y : Mat (2 * D.b) _) (i j) (h : j < i → f (y i j) = 0) : f (toMat t y i j) = f (y i j) := by
    obtain l | l := le_or_gt i j <;> simp [toMat_apply, wt_of_le, l, h]
  refine RankInduction₂.Blk.ext rfl (by simp only [Loc.block, s]; rfl) ?_
  ext v g i j
  have tr := (cz_le_iff_mem.1 l).2.2.1 v g i j
  simp only [RankInduction₂.Blk.map, Loc.block, s, Out] at tr ⊢
  split_ifs at tr ⊢
  · exact k _ (P.c v g).y i j tr
  · rw [Matrix.submatrix_id_id, Matrix.map_apply, Matrix.transpose_apply, k _ (P.c v g).y.transpose j i tr]; rfl

theorem map_blockL [Algebra O R] {f : _ →ₐ[O] R} (l : genericParallelLegIdeal O D ≤ RingHom.ker f) : (uB O D).map (f.comp (blockAlgHom O D)) = whole ((uQ O D Empty _).map f) :=
  map_block (fun a => by rw [uQ, loc_co_of]; exact Ser.X_mem _) f (le_sup_right.trans ((genericPrime_spec O D).2.1.trans l))

theorem w_eq [Algebra O R] {f : _ →ₐ[O] R} (l : genericParallelLegIdeal O D ≤ RingHom.ker f) : f (blockAlgHom O D (uB O D).w) = 0 :=
  (congrArg RankInduction₂.Blk.w (map_blockL l)).trans (cz_le_iff_mem.1 (le_sup_right.trans ((genericPrime_spec O D).2.1.trans l))).2.1

theorem block_comps [Algebra O R] {z : PlainUniversalRingEmpty O D (2 * D.b) →ₐ[O] R} (l : genericParallelLegIdeal O D ≤ RingHom.ker (z.comp (comps O D _))) (h : conditionSolutionIdeal O 0 D.F (blk D 0) S ≤ RingHom.ker z) :
    z.comp (blockP O D _ 0) = (z.comp (comps O D _)).comp (blockAlgHom O D) := by
  have k (f : 𝔹 O D →ₐ[O] R) (a) : f (Ser.X O a) = ((uB O D).map f).co a := by cases a <;> simp [RankInduction₂.Blk.co, uB, RankInduction₂.Blk.of, Matrix.one_apply]
  refine AlgHom.ext fun r => (RingHom.sub_mem_ker_iff z).1 (Ser.sub_mem (blockP O D _ 0) ((comps O D _).comp (blockAlgHom O D)) (fun a => (RingHom.sub_mem_ker_iff z).2 ?_) r)
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, ← AlgHom.comp_assoc, k, k, map_blockL l, blockP,
    map_block (Z := ∅) (fun a => Pl.uP_mem' (.inl (.loc a))) z (le_sup_right.trans h), Lo.map_comp, map_comps]
  rfl

variable [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C]

theorem hasLocalConditionAtP_of_allEmbeddings {y : Lo.TriangularComponentFamily D (2 * D.b) R} (φ : R → C) (t) (h : ∀ v, up v.1 ∧ v ∈ DistinguishedWildPrimes D → LocalConditionAtAllEmbeddings (fun g => (y v g).map φ) (.last _) (D.h 0 - D.h (.last _))) :
    HasLocalConditionAtP (whole ((Lo.flag t (Lo.par y)).map φ)) := fun u π => by
  have := h _ ⟨Lo.up_base u.1, (Lo.base_mem_VV_iff _).2 u.2⟩ (π.g * carry D u) _ (fun s => Lo.pull u.1 (π.e s))
    (by rw [D.B.place_mul, π.place, inv_smul_eq_iff, (Lo.carry_spec _).2]) fun s => by simp only [Lo.pull_val, π.eq, D.B.dec_apply]; group
  convert this using 2 with s
  show ite _ ((ite _ _ _ : Mat _ R).map φ) ((ite _ _ _ : Mat _ R).map φ).transpose = _
  split_ifs
  · rfl
  · rw [← map_inv π.e, inv_inv]; rfl

variable [CharZero C] [IsAlgClosed C] [Algebra O C]

variable (C) in
theorem exists_comps {X : Set (PlainLocalUniversalRing O D Empty (2 * D.b))} (c : X.Countable) :
    ∃ z : _ →ₐ[O] C, Module.Finite O z.range ∧ genericParallelLegIdeal O D ≤ RingHom.ker z ∧ (∀ x ∈ X, z x = 0 → x ∈ genericParallelLegIdeal O D) ∧ IsAlg (RingHom.ker z) := by
  obtain ⟨q, l, hp, u, o, min⟩ := genericPrime_spec O D
  have k (I) : (cz D .univ).ideal O (uQ O D Empty (2 * D.b)) ≤ I ↔ (cz D .univ).ideal ℤ_[p] (uQ ℤ_[p] D Empty _) ≤ I.comap (inc O) := by
    rw [← conditionIdeal_map_le_iff_le_comap (O' := O) _ fun a => by rw [inc_alg, map_padicIntHom₂ (padicIntHom p O)]]
    simp only [uQ, loc_map_of, inc_X]
  obtain ⟨z, a, b, c, -, d⟩ := (cuts_loc _ O D).exists_point (cuts_loc _ ℤ_[p] D) q (le_sup_left.trans l) hp c
    (fun Q q a b c => min Q q (sup_le a ((k _).2 (((k _).1 (le_sup_right.trans l)).trans b))) fun m => o (c m)) (Algebra.ofId O _) (v₀ := Algebra.ofId O C)
    (.of_surjective (AlgHom.rangeRestrict _).toLinearMap (AlgHom.rangeRestrict_surjective _))
    (((RingHom.injective_iff_ker_eq_bot _).1 (TripodSolutions.EqualComponents.inj_of_finite (.self O) (algebraMap O C) (NeZero.ne _))).trans_le bot_le)
  exact ⟨z, a, b, c, d⟩

variable (bd : ∀ a, ‖algebraMap O C a‖ ≤ 1)
include bd

theorem exists_gen {X : Set (PlainLocalUniversalRing O D Empty (2 * D.b))} (cX : X.Countable) (out : ∀ x ∈ X, x ∉ genericParallelLegIdeal O D) : ∃ z : _ →ₐ[O] C,
    ((Module.Finite O z.range ∧ genericParallelLegIdeal O D ≤ RingHom.ker z ∧ HasLocalConditionAtP ((uB O D).map (z.comp (blockAlgHom O D)))) ∧
      ∀ a, z (Ser.X O a) ∈ Set.range (algebraMap (PadicAlgCl p) C)) ∧ ∀ x ∈ X, z x ≠ 0 := by
  obtain ⟨-, l, -, u, o, min⟩ := genericPrime_spec O D
  obtain ⟨z, fin, le, gen, alg⟩ := exists_comps C (cX.insert u)
  replace le := l.trans le
  obtain ⟨E, _, a, sm, pl, e, -⟩ := exists_finiteDimensional_field_of_definition bd (cuts_loc _ O D) (cuts_loc _ ℤ_[p] D) (le_sup_left.trans le) alg Fin.elim0
  have cond {z : _ →ₐ[O] C} {P} (e : (uQ O D Empty (2 * D.b)).map z = Loc.map (emb C E) P) :
      (cz D .univ).ideal O (uQ O D Empty _) ≤ RingHom.ker z ↔ (cz D .univ).ideal ℤ_[p] P = ⊥ := by
    rw [Lo.ideal_le_ker, e, ← le_bot_iff, conditionIdeal_map_le_iff_le_comap (O := ℤ_[p]) _ fun a => by rw [algebraMap_padicIntHom_eq_algebraMap bd, ← val_algebraMap_padicIntHom (E := E)]; rfl, Ideal.comap_bot_of_injective _ emb_inj, le_bot_iff]
  obtain ⟨t, y, h, pa, q⟩ : ∃ t y, Lo.Flag (cz D .univ) ℤ_[p] (IntegerSubring₂ E) t y ∧ Lo.par y = y ∧ Lo.flag t y = .of fun i => a (.inl i) :=
    ⟨_, _, Lo.of_isPlLoc pl ((cond (by simp only [uQ, loc_map_of, e])).1 (le_sup_right.trans le))⟩
  have co (i) : (Lo.flag t y).co i = a (.inl i) := by rw [q, loc_co_of]
  choose c ok ev using fun v => exists_dir (h.loc v) (fun g i => Set.mem_of_eq_of_mem (co (.par (.δ v g i))) (sm _)) (emb C E) fun _ => rfl
  choose d hd using co_line t y c
  simp only [pa, co] at hd
  have fl (x) := Lo.Flag.parallel (y := fun v g => y v g + x • c v g) ⟨h.zero, h.modp, fun v => ok v x⟩ isPar_auxCondition
  obtain ⟨x, v2, z, fin, le, ne, e⟩ := exists_line bd (cuts_loc _ O D) fin (d := Sum.elim d 0) e (fun B _ _ j _ x => by
    simp only [Sum.elim_inl, hd, ← loc_co_map, Lo.of_co]
    exact ((fl x).isPlLoc Lo.par_par).map isAssociativeExponents_zero j (·.localHom _)) (cX.insert u) (fun g m z => (Set.forall_mem_insert (P := (· ∉ genericParallelLegIdeal O D))).2 ⟨o, out⟩ g m (gen g m z))
    (eventually_all.2 ev)
  have q : (uQ O D Empty _).map z = (Lo.flag t (Lo.par fun v g => y v g + x • c v g)).map (emb C E) := by
    simp only [uQ, loc_map_of, e, Sum.elim_inl, hd, ← loc_co_map, Lo.of_co]
  replace le := min _ (RingHom.ker_isPrime z) (sup_le le ((cond q).2 (fl x).ideal)) (ne u (.inl rfl))
  exact ⟨z, ⟨⟨fin, le, by rw [map_blockL le, q]; exact hasLocalConditionAtP_of_allEmbeddings _ _ v2⟩, fun i => ⟨_, (e i).symm⟩⟩, fun g m => ne g (.inr m)⟩

theorem exists_above {B : Bases O A} (U : Lo.IsUnobstructedBasePoint (B.pt 0 (2 * D.b)) (quiet D (0 + 2 * D.b)) S) {v₀ : _ →ₐ[O] C} (fin : Module.Finite O v₀.range) (l : genericParallelLegIdeal O D ≤ RingHom.ker v₀)
    (alg : ∀ a, v₀ (Ser.X O a) ∈ Set.range (algebraMap (PadicAlgCl p) C)) {X : Set (PlainUniversalRingEmpty O D (2 * D.b))} (c : X.Countable) :
    ∃ z : _ →ₐ[O] C, Module.Finite O z.range ∧ fib S B (RingHom.ker v₀) ≤ RingHom.ker z ∧ (∀ x ∈ X, z x = 0 → x ∈ fib S B (RingHom.ker v₀)) ∧
      z.comp (comps O D _) = v₀ ∧ IsAlg (RingHom.ker z) := by
  have hp : (p : PlainLocalUniversalRing O D Empty _) ∉ RingHom.ker v₀ := by rw [RingHom.mem_ker, map_natCast]; exact NeZero.ne _
  obtain ⟨q, ge, le, co, -⟩ := fib_spec U (RingHom.ker_isPrime v₀) l hp
  refine (cuts_plainSolutionIdeal _ O S).exists_point (cuts_plainSolutionIdeal _ ℤ_[p] S) q ge (by rwa [← co, Ideal.mem_comap, map_natCast] at hp) c (fun Q q a b d => ?_) _ fin co.ge
  obtain ⟨r, hr⟩ := AnalyticLocalRing.ex (O := ℤ_[p]) (Sum.elim (withOrderParameter (uP ℤ_[p] D Empty (2 * D.b)).toLoc 0).co Empty.elim) (Sum.forall.2 ⟨fun a => by
    have : (uP ℤ_[p] D Empty (2 * D.b)).co (.inl (.loc a)) ∈ maximalIdeal _ := by rw [uP, Pl.co_of]; exact Ser.X_mem _
    generalize uP ℤ_[p] D Empty (2 * D.b) = P at this
    cases a
    exacts [this, zero_mem _, this], nofun⟩)
  have X (i) : comps O D _ (Ser.X O (.inl i)) = inc O (r (Ser.X _ (.inl i))) := by
    rw [co_eq map_comps, hr, Sum.elim_inl, ← loc_co_map, show uP O D Empty _ = (uP ℤ_[p] D Empty (2 * D.b)).map (inc O) by simp only [uP, Pl.map_of, inc_X]]
    generalize uP ℤ_[p] D Empty (2 * D.b) = P
    exact congrArg (fun t => (withOrderParameter (P.toLoc.map (inc O)) t).co i) (funext fun _ => (map_zero (inc O)).symm)
  exact sat_le q (sup_le a (Ideal.map_le_iff_le_comap.2 (ker_le (cuts_loc _ O D) (cuts_loc _ ℤ_[p] D) (isAlg_of bd fin alg)
    (le_sup_left.trans ((genericPrime_spec O D).2.1.trans l)) r (Sum.forall.2 ⟨X, nofun⟩) q ((cuts_plainSolutionIdeal _ O S).quot q a) co b d))) (d.trans le)

end ArtinAllFields.EF.LocalAtP.CriticalPoints₂.Pn
