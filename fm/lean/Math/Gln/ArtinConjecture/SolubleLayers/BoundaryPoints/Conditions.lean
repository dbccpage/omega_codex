import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.SelmerConditions.Point
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Selmer.Lifting
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.GaloisNumbers
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Twist

open Matrix Function Module LinearMap Filter IsLocalRing

namespace ArtinSoluble.D.Cond
open Tate Selmer Lines

variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {S Z : Set (Place p)} {A R k ν σ : Type} [CommRing A] [CommRing R] [Field k]
  [Algebra A R] [Algebra A k] [Algebra R k] [Fintype ν] [DecidableEq ν] [Fintype σ] {v : σ → Place p}

structure IsGalUnit (A : Type) [CommRing A] [Algebra A R] [Algebra A k] (ρ : MatRep K.toSubgroup ν R) (S Z : Set (Place p))
    (L : Submodule R (∀ i, Loc K.toSubgroup (v i) → ν → R)) (L₀ : Submodule k (∀ i, Loc K.toSubgroup (v i) → ν → k))
    (Ln : Set (Marked p)) (ℓ e : Marked p → ν → R) (D : Finset (Marked p) → R) : Prop where
  surj : Surjective (algebraMap R k)
  nonempty : Z.Nonempty
  cond : IsCond A ρ S Z L
  reg : IsRegular A (ρ.base k) S Z L₀
  inv : ∀ i, ∀ y ∈ localInv (ρ.base k).lin (v i), ∃ x ∈ localInv ρ.lin (v i), algebraMap R k ∘ x = y
  gen : ∃ (m : ℕ) (x : Fin m → _), Bd ρ v ⊔ Submodule.span R (Set.range x) = L ∧
    Bd (ρ.base k) v ⊔ Submodule.span k (Set.range fun t i => red k (x t i)) = L₀ ∧ m + finrank k (Bd (ρ.base k) v) ≤ finrank k L₀
  line : ∀ q ∈ Ln, IsLine ρ S q (ℓ q) (e q)
  unit : ∀ J : Finset _, ↑J ⊆ Ln → Distinct K J →
    (IsUnit (D J) ↔ SelmerCocycles₂ A (ρ.base k) S L₀ (red k ℓ) J ≤ range (cobd (ρ.base k).lin))

structure IsGalNum (A : Type) [CommRing A] [Algebra A R] [Algebra A k] (ρ : MatRep K.toSubgroup ν R) (S Z : Set (Place p))
    (L : Submodule R (∀ i, Loc K.toSubgroup (v i) → ν → R)) (L₀ : Submodule k (∀ i, Loc K.toSubgroup (v i) → ν → k))
    (Ln : Set (Marked p)) (ℓ e : Marked p → ν → R) (D : Finset (Marked p) → R) : Prop
    extends IsGalUnit A ρ S Z L L₀ Ln ℓ e D where
  green : ∀ W : Finset _, ↑W ⊆ Ln → Distinct K W → ∀ J ⊆ W, IsUnit (D J) → (∀ y, ∃ h ∈ Y A ρ S L W, co K ℓ J W h = y) ∧
    ∀ h : W → _, (∀ j, h j ∈ Y A ρ S L W ∧ co K ℓ J W (h j) = Pi.single j 1) →
      ∀ J' ⊆ W, D J' = D J * (of fun j => co K ℓ J' W (h j)).det

theorem det_two (M : Matrix ν ν R) {a b : ν} (hab : a ≠ b) (h : ∀ i, i ≠ a → i ≠ b → ∀ j, M j i = (1 : Matrix ν ν R) j i) :
    M.det = M a a * M b b - M a b * M b a := by
  have : M = 1 + of (fun j (t : Fin 2) => if t = 0 then (M - 1) j a else (M - 1) j b) *
      of fun (t : Fin 2) i => if t = 0 then (1 : Matrix ν ν R) a i else (1 : Matrix ν ν R) b i := by
    ext j i
    by_cases ha : a = i
    · subst ha; simp [Matrix.mul_apply, hab.symm]
    by_cases hb : b = i
    · subst hb; simp [Matrix.mul_apply, hab]
    simp [Matrix.mul_apply, ha, hb, h i (Ne.symm ha) (Ne.symm hb)]
  conv_lhs => rw [this, det_one_add_mul_comm, det_fin_two]
  simp [Matrix.mul_apply, Matrix.one_apply, hab, hab.symm]

theorem exists_compl {V : Type} [AddCommGroup V] [Module k V] (B C : Submodule k V) [FiniteDimensional k C] :
    ∃ U ≤ C, Disjoint U B ∧ B ⊓ C ⊔ U = C ∧ finrank k C = finrank k ↥(B ⊓ C) + finrank k U := by
  obtain ⟨U, h1, h2⟩ := IsModularLattice.exists_disjoint_and_sup_eq (inf_le_right : B ⊓ C ≤ C)
  have le : U ≤ C := le_sup_right.trans h2.le
  have := Submodule.finiteDimensional_of_le le
  refine ⟨U, le, disjoint_iff_inf_le.2 fun x hx => h1.le_bot ⟨⟨hx.2, le hx.1⟩, hx.1⟩, h2, ?_⟩
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, h2, h1.eq_bot, finrank_bot, add_zero]

variable [CA.IsCNL A] {ρ : MatRep K.toSubgroup ν R} {L : Submodule R (∀ i, Loc K.toSubgroup (v i) → ν → R)}
  {L₀ : Submodule k (∀ i, Loc K.toSubgroup (v i) → ν → k)} {Ln Ln' : Set (Marked p)} {ℓ e : Marked p → ν → R}
  {D : Finset (Marked p) → R} {J W : Finset (Marked p)} {l₀ e₀ : ν → R} [IsLocalRing R]

theorem exists_isClasses (hs : Surjective (algebraMap R k)) {U} (hU : U ≤ (ρ.base k).cocycles A S)
    (hf : FiniteDimensional k ((ρ.base k).cocycles A S)) (hd : Disjoint U (range (cobd (ρ.base k).lin))) (l : ν → R) :
    ∃ U', IsClasses (ρ.map (residue R)) U' (finrank k U) ∧ ∀ Q : Finset (Marked p),
      (∀ a ∈ U', (∀ q ∈ Q, fq K (residue R ∘ l) q a = 0) → a = 0) →
        ∀ a ∈ U, (∀ q ∈ Q, (algebraMap R k ∘ l) ⬝ᵥ a (inK K q.φ) = 0) → a = 0 := by
  have := Submodule.finiteDimensional_of_le hU
  have := IsLocalHom.of_surjective _ hs
  obtain ⟨j, hj⟩ : ∃ j : k ≃+* ResidueField R, (j : k →+* _).comp (algebraMap R k) = residue R :=
    ⟨(RingEquiv.ofBijective (ResidueField.lift (algebraMap R k)) ⟨RingHom.injective _, .of_comp (g := residue R) hs⟩).symm,
      RingHom.ext fun _ => by rw [RingHom.comp_apply, RingHom.coe_coe, RingEquiv.symm_apply_eq]; rfl⟩
  rw [← hj]
  let f : (K.toSubgroup → ν → k) →ₛₗ[(j : k →+* ResidueField R)] K.toSubgroup → ν → ResidueField R :=
    ⟨⟨fun h g => j ∘ h g, fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩
  have fi : Injective f := j.injective.comp_left.comp_left
  have hl : ∀ g x, j ∘ (ρ.base k).lin g x = (ρ.map ((j : k →+* _).comp (algebraMap R k))).lin g (j ∘ x) :=
    fun g x => funext (RingHom.map_mulVec (j : k →+* ResidueField R) (ρ.base k g) x)
  refine ⟨U.map f, ⟨?_, ?_, ?_, Module.Finite.of_surjective _ (f.submoduleMap_surjective U), ?_⟩, fun Q H a ha h0 => fi ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ g h
    exact (congrArg (j ∘ ·) ((hU ha).mul g h)).trans ((map_comp_add j _ _).trans (congrArg _ (hl _ _)))
  · rintro _ ⟨a, ha, rfl⟩ g
    exact (eventually_eq_of_isCont (hU ha).cont g).mono fun _ h => congrArg (j ∘ ·) h
  · rintro _ ⟨a, ha, rfl⟩ ⟨x, hx⟩
    obtain ⟨x, rfl⟩ := j.surjective.comp_left x
    rw [show a = 0 from hd.le_bot ⟨ha, x, fi (Eq.trans (funext fun g =>
      (map_comp_sub j ((ρ.base k).lin g x) x).trans (by rw [hl]; rfl)) hx)⟩, map_zero]
  · exact congrArg Cardinal.toNat (rank_eq_of_equiv_equiv j (AddEquiv.ofBijective (f.submoduleMap U)
      ⟨fun _ _ h => Subtype.ext (fi (congrArg Subtype.val h)), f.submoduleMap_surjective U⟩) j.bijective
      (f.submoduleMap U).map_smulₛₗ).symm
  · rw [map_zero]
    exact H _ ⟨a, ha, rfl⟩ fun q hq => ((j : k →+* ResidueField R).map_dotProduct (algebraMap R k ∘ l) (a _)).symm.trans
      (by rw [h0 q hq, map_zero])

variable [IsScalarTower A R k]

namespace IsGalUnit
variable (g : IsGalUnit A ρ S Z L L₀ Ln ℓ e D)
include g

theorem lines (h : ↑J ⊆ Ln) (d : Distinct K J) : AreLines ρ S ℓ e J := ⟨fun q hq => g.line q (h hq), d⟩

theorem lines₀ (h : ↑J ⊆ Ln) (d : Distinct K J) : AreLines (ρ.base k) S (red k ℓ) (red k e) J :=
  ⟨fun q hq => (g.line q (h hq)).base k, d⟩

theorem corank (hL : ∀ᶠ q in fresh p, q ∈ Ln' → q ∈ Ln ∧ ℓ q = l₀ ∧ e q = e₀) (hJ : ↑J ⊆ Ln) (d : Distinct K J) :
    ∃ n, Corank ρ (ρ.tate A) Ln' l₀ e₀ D J n := by
  obtain ⟨f1, f2, -⟩ := g.reg.fd J
  obtain ⟨B, hB, le, hb⟩ := g.reg.exists_dual (g.lines₀ hJ d)
  have := Submodule.finiteDimensional_of_le hB
  obtain ⟨U, hU, dU, sU, rU⟩ := exists_compl (range (cobd (ρ.base k).lin)) (SelmerCocycles₂ A (ρ.base k) S L₀ (red k ℓ) J)
  rw [inf_eq_left.2 (g.reg.cobd_le (g.lines₀ hJ d))] at sU rU
  obtain ⟨V, hV, dV, rV⟩ : ∃ V ≤ B, Disjoint V (range (cobd ((ρ.base k).tate A).lin)) ∧ finrank k V = finrank k U := by
    obtain ⟨V, hV, dV, -, rV⟩ := exists_compl (range (cobd ((ρ.base k).tate A).lin)) B
    obtain ⟨x, hx⟩ := exists_linearIndependent_of_le_finrank (R := k) (M := V) (n := finrank k U) (by
      linarith [finrank_cobd' g.reg.inv, finrank_cobd' g.reg.inv_tate,
        Submodule.finrank_mono (inf_le_left : range (cobd ((ρ.base k).tate A).lin) ⊓ B ≤ _)])
    have le := V.map_subtype_le (.span k (.range x))
    exact ⟨_, le.trans hV, dV.mono_left le, by rw [Submodule.finrank_map_subtype_eq, finrank_span_eq_card hx, Fintype.card_fin]⟩
  have := Submodule.finiteDimensional_of_le hV
  have hV' := (hV.trans hB).trans inf_le_left
  rw [MatRep.tate_base] at hV' f2 dV
  obtain ⟨U', cU, detU⟩ := exists_isClasses g.surj (fun _ h => (hU h).1.1) f1 dU l₀
  obtain ⟨V', cV, dworkFibreDeterminant_holds⟩ := exists_isClasses g.surj hV' f2 dV e₀
  refine ⟨_, U', V', cU, rV ▸ cV, _, hL.and (fresh_ne J), fun Q hQ dQ cQ h1 h2 => ?_⟩
  have hq := fun q hq => (hQ q hq).1.1 (hQ q hq).2
  have hW : ↑(J ∪ Q) ⊆ Ln := fun q h => (Finset.mem_union.1 h).elim (@hJ q) fun h => (hq q h).1
  have dW := d.union dQ fun q hq => (hQ q hq).1.2
  have lW := g.lines₀ hW dW
  refine (g.unit _ hW dW).2 fun h hh => ?_
  have hf := co_self_eq_zero.1 hh.2
  have sur : Surjective (co K (red k e) Q Q ∘ₗ V.subtype) := (injective_iff_surjective_of_finrank_eq_finrank (by simp [rV, cQ])).1 <|
    (injective_iff_map_eq_zero _).2 fun b H => Subtype.ext (dworkFibreDeterminant_holds Q h2 b b.2 fun q h => (hq q h).2.2 ▸ co_self_eq_zero.1 H q h)
  have : co K (red k ℓ) J (J ∪ Q) h = 0 := funext fun ⟨q, H⟩ => by
    by_cases hqJ : q ∈ J
    · simpa [co_apply, hqJ] using hf q H
    obtain ⟨b, eb⟩ := sur fun a => if a.1 = q then 1 else 0
    have eb : ∀ a ∈ J ∪ Q, red k e a ⬝ᵥ b.1 (inK K a.φ) = if a = q then 1 else 0 := fun a ha => (Finset.mem_union.1 ha).elim
      (fun ha => by rw [co_self_eq_zero.1 (hb b (hV b.2)).2 a ha, if_neg (ne_of_mem_of_not_mem ha hqJ)])
      fun ha => by simpa [co_apply, ha] using congrFun eb ⟨a, ha⟩
    have := g.reg.recip lW hh.1.1 ⟨MatRep.cocycles_mono (lev_mono Finset.subset_union_left) (hB (hV b.2)).1, (hB (hV b.2)).2⟩
    rw [(hb b (hV b.2)).1 _ hh.1.2, Finset.sum_eq_single_of_mem q H fun a ha n => by simp [atLine, hf a ha, eb a ha, n]] at this
    simpa [co_apply, hqJ, atLine, hf q H, eb q H] using this
  obtain ⟨x, hx, a, ha, rfl⟩ := Submodule.mem_sup.1 (sU.ge (lW.mem_Sel g.reg.rep Finset.subset_union_left hh.1 this))
  have := co_self_eq_zero.1 ((Submodule.add_mem_iff_right _ (g.reg.cobd_le lW hx)).1 hh).2
  rwa [detU Q h1 a ha fun q h => (hq q h).2.1 ▸ this q (Finset.mem_union_right _ h), add_zero]

theorem exists_dual (hJ : ↑J ⊆ Ln) (d : Distinct K J) (hu : IsUnit (D J)) (y : J → R) :
    ∃ b ∈ (ρ.tate A).selmerCocyclesTrivialOn A (lev K S J) (S \ Z), (∀ x ∈ L, pr A x b = 0) ∧ co K e J J b = y := by
  have := IsLocalHom.of_surjective _ g.surj
  have c := g.cond
  have h0 := (g.unit J hJ d).1 hu
  have l := g.lines₀ hJ d
  obtain ⟨m, x, hx, hx₀, hm⟩ := g.gen
  obtain ⟨G, hG⟩ := c.exists_forms e J (lev K S J) (S \ Z) hx
  obtain ⟨o, -⟩ := c.reps.surj _ g.nonempty.some_mem
  have lift := exists_lift_tate (S := lev K S J) (Z := lev K Z J) g.surj c.complex (Bundle.level c.level _)
    (fun g hg w => Or.imp (c.stable g hg w) ((isPrimeSet_primes _ _).stable g hg w)) (Set.union_subset_union_left _ c.subset)
    (c.rep.mono Set.subset_union_left) (l.reps c.stable c.subset c.reps) (.inl o) (fun h hh => h0
      ⟨⟨hh.1, g.reg.bd fun i _ => (mem_trivialOn_iff hh.1 c.reps).1 (fun w hw => hh.2 w (.inl hw)) i⟩,
        co_self_eq_zero.2 fun q hq => by
          obtain ⟨a, ha⟩ := hh.2 q.w (.inr (Bundle.mem_primes _ (Subtype.val : J → _) ⟨q, hq⟩))
          rw [ha _ (Bundle.φ_smul (l.line q hq).std.1), MatRep.lin_apply, dotProduct_sub, dotProduct_mulVec, (l.line q hq).row,
            sub_self]⟩) (by
      rintro (i | q) y hy
      · exact g.inv i y hy
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (((l.line q q.2).localInv_eq g.reg.rep).le hy)
      obtain ⟨a, rfl⟩ := g.surj a
      exact ⟨_, ((g.line q (hJ q.2)).localInv_eq c.rep).ge (Submodule.mem_span_singleton.2 ⟨a, rfl⟩),
        funext fun _ => map_mul (algebraMap R k) _ _⟩)
  rw [l.diff c.level.stable] at lift
  have : ∀ y, ∃ b, algebraMap R k ∘ G b = y := fun y => by
    obtain ⟨b₀, hb₀, rfl⟩ := g.reg.dual_surj l h0 hx₀ hm y
    obtain ⟨b, hb, rfl⟩ := lift b₀ hb₀
    refine ⟨⟨b, hb⟩, ?_⟩
    rw [hG]; ext (t | q)
    · exact (map_sum (algebraMap R k) _ _).trans (Finset.sum_congr rfl fun i _ => ((c.rep.isTate (v i)).pair_algHom
        (c.cocycle _ (hx.le (Submodule.mem_sup_right (Submodule.subset_span ⟨t, rfl⟩))) i) (loc_mem hb.1 _)
        (IsScalarTower.toAlgHom A R k)).symm)
    · exact (algebraMap R k).map_dotProduct _ _
  choose b hb using fun t => this ((1 : Matrix (Fin m ⊕ J) _ k) t)
  obtain ⟨a, ha⟩ := (vecMul_surjective_iff_isUnit (A := of fun t => G (b t))).2 (by
    rw [Matrix.isUnit_iff_isUnit_det, ← isUnit_map_iff (algebraMap R k), RingHom.map_det,
      show (algebraMap R k).mapMatrix (of fun t => G (b t)) = 1 from funext hb]; simp) (Sum.elim 0 y)
  obtain ⟨b, H⟩ : ∃ b, G b = Sum.elim (0 : Fin m → R) y :=
    ⟨∑ t, a t • b t, by simp only [← ha, vecMul_eq_sum, map_sum, _root_.map_smul]; rfl⟩
  rw [hG] at H
  exact ⟨b, b.2, c.pr_eq_zero_of_generators hx b.2 fun t => congrFun H (.inl t), funext fun q => congrFun H (.inr q)⟩

end IsGalUnit

theorem IsGalNum.dvd (g : IsGalNum A ρ S Z L L₀ Ln ℓ e D) {q w a b} (hW : ↑(insert w (insert q J)) ⊆ Ln)
    (dW : Distinct K (insert w (insert q J))) (nq : q ∉ J) (nw : w ∉ insert q J) (hu : IsUnit (D (insert q J)))
    (ha : a ∈ Y A ρ S L (insert q J)) (fa : ∀ z ∈ insert q J, ℓ z ⬝ᵥ a (inK K z.φ) = if z = q then 1 else 0)
    (hb : b ∈ (ρ.tate A).selmerCocyclesTrivialOn A (lev K S (insert q J)) (S \ Z)) (ob : ∀ x ∈ L, pr A x b = 0)
    (fb : ∀ z ∈ insert q J, e z ⬝ᵥ b (inK K z.φ) = if z = q then D (insert q J) else 0) :
    D J ∣ D (insert w J) - fq K (ℓ w) w a * fq K (e w) w b := by
  have le := Finset.subset_insert w (insert q J)
  have qI := Finset.mem_insert_self q J
  have wW := Finset.mem_insert_self w (insert q J)
  have qw : q ≠ w := ne_of_mem_of_not_mem qI nw
  have τw := (g.lines hW dW).τ_mem le wW nw
  obtain ⟨ex, ratio⟩ := g.green _ hW dW _ le hu
  have : ∀ j, ∃ h, (h ∈ Y A ρ S L (insert w (insert q J)) ∧
      co K ℓ (insert q J) (insert w (insert q J)) h = Pi.single j 1) ∧ (j.1 = q → h = a) := fun j => by
    by_cases hj : j.1 = q
    · refine ⟨a, ⟨⟨MatRep.cocycles_mono (lev_mono le) ha.1, ha.2⟩, funext fun ⟨z, hz⟩ => ?_⟩, fun _ => rfl⟩
      simp only [co_apply, Pi.single_apply, Subtype.ext_iff, hj]
      rcases Finset.mem_insert.1 hz with rfl | hz
      · rw [if_neg nw, ha.1.unr _ τw, if_neg qw.symm, dotProduct_zero]
      · rw [if_pos hz]; exact fa z hz
    · exact (ex _).imp fun _ h => ⟨h, fun h => (hj h).elim⟩
  choose h hh hha using this
  have hc : ∀ j z (hz : z ∈ insert q J), ℓ z ⬝ᵥ h j (inK K z.φ) = if z = j.1 then 1 else 0 := fun j z hz => by
    simpa only [co_apply, hz, if_true, Pi.single_apply, Subtype.ext_iff] using congrFun (hh j).2 ⟨z, le hz⟩
  have two := fun J' (h1 : J ⊆ J') h2 => (ratio h hh J' h2).trans (congrArg _ (det_two _ (a := ⟨q, le qI⟩) (b := ⟨w, wW⟩)
    (by simpa using qw) fun ⟨z, hz⟩ n1 n2 j => by
      have : z ∈ J := by simp at n1 n2; simpa [n1, n2] using hz
      simp only [of_apply, co_apply, h1 this, if_true, hc j z (Finset.mem_insert_of_mem this), Matrix.one_apply,
        Subtype.ext_iff, eq_comm]))
  have e1 := two J le_rfl ((Finset.subset_insert _ _).trans le)
  have e2 := two (insert w J) (Finset.subset_insert _ _) (Finset.insert_subset_insert _ (Finset.subset_insert _ _))
  simp only [of_apply, co_apply, hha ⟨q, le qI⟩ rfl, Finset.mem_insert, nq, qw, mt Finset.mem_insert_of_mem nw, or_false,
    if_true, if_false] at e1 e2
  have e3 := g.cond.recip (g.lines hW dW) (hh ⟨w, wW⟩).1.1 ⟨MatRep.cocycles_mono (lev_mono le) hb.1, hb.2⟩
  have sw := congrFun (hh ⟨w, wW⟩).2 ⟨w, wW⟩
  simp only [co_apply, nw, if_false, Pi.single_eq_same] at sw
  rw [ob _ (hh _).1.2, Finset.sum_insert nw, Finset.sum_eq_single_of_mem q qI fun z hz n => by
    simp [atLine, fb z hz, n, hc _ z hz, ne_of_mem_of_not_mem hz nw]] at e3
  simp only [atLine, sw, hb.1.unr _ τw, fb q qI, hc _ q qI, qw, if_true, if_false, dotProduct_zero] at e3
  exact ⟨ℓ w ⬝ᵥ h ⟨w, wW⟩ (inK K w.φ), by
    rw [e1, e2, sw, ha.1.unr _ τw, dotProduct_zero, fq_eq_dotProduct, fq_eq_dotProduct]; linear_combination -(ℓ w ⬝ᵥ a (inK K w.φ)) * e3⟩

theorem IsGalNum.adjugate (g : IsGalNum A ρ S Z L L₀ Ln ℓ e D)
    (hL : ∀ᶠ q in fresh p, q ∈ Ln' → q ∈ Ln ∧ ℓ q = l₀ ∧ e q = e₀) (hJ : ↑J ⊆ Ln) (d : Distinct K J) :
    Adjugate ρ (ρ.tate A) Ln' l₀ e₀ D J := by
  have ins : ∀ {J : Finset (Marked p)} {q}, ↑J ⊆ Ln → Distinct K J → q ∈ Ln → (∀ a ∈ J, a.w.char ≠ q.w.char) →
      ↑(insert q J) ⊆ Ln ∧ Distinct K (insert q J) ∧ q ∉ J := fun {J q} hJ d hq n =>
    ⟨by simpa using Set.insert_subset hq hJ, by simpa using d.union (.singleton q) (by simpa using n), fun h => n q h rfl⟩
  intro H
  obtain ⟨q, ⟨hq, hu⟩, h1, h2⟩ := (H.and_eventually (hL.and (fresh_ne J))).exists
  obtain ⟨hI, dI, nq⟩ := ins hJ d (h1 hq).1 h2
  obtain ⟨a, ha, fa⟩ := (g.green _ hI dI _ le_rfl hu).1 fun z => if z.1 = q then 1 else 0
  obtain ⟨b, hb, ob, fb⟩ := g.exists_dual hI dI hu fun z => if z.1 = q then D (insert q J) else 0
  simp only [funext_iff, co_apply, Finset.coe_mem, if_true] at fa fb
  rw [Subtype.forall] at fa fb
  refine ⟨a, ha.1.mul, b, hb.1.mul, eventually_eq_of_isCont ha.1.cont, eventually_eq_of_isCont hb.1.cont, ?_⟩
  filter_upwards [hL, fresh_ne (insert q J)] with w h1 h2 hw
  obtain ⟨hw, rfl, rfl⟩ := h1 hw
  obtain ⟨hW, dW, nw⟩ := ins hI dI hw h2
  exact g.dvd hW dW nq nw hu ha fa hb ob fb

theorem IsGalUnit.of_field {ρ : MatRep K.toSubgroup ν k} {ℓ e : Marked p → ν → k} {D : Finset (Marked p) → k}
    (c : IsRegular A ρ S Z L₀) (hZ : Z.Nonempty) (line : ∀ q ∈ Ln, IsLine ρ S q (ℓ q) (e q))
    (zero : ∀ J : Finset _, ↑J ⊆ Ln → Distinct K J → (D J ≠ 0 ↔ SelmerCocycles₂ A ρ S L₀ ℓ J ≤ range (cobd ρ.lin))) :
    IsGalUnit A ρ S Z L₀ L₀ Ln ℓ e D where
  surj := surjective_id
  nonempty := hZ
  cond := c.1
  reg := c
  inv _ y hy := ⟨y, hy, rfl⟩
  gen := by
    have := (c.fd ∅).2.2.2.1
    obtain ⟨U, hU, -, s, r⟩ := exists_compl (Bd ρ v) L₀
    have := Submodule.finiteDimensional_of_le hU
    rw [inf_eq_left.2 c.bd] at s r
    have : Bd ρ v ⊔ Submodule.span k (Set.range (U.subtype ∘ finBasis k U)) = L₀ := by
      rwa [Set.range_comp, Submodule.span_image, Basis.span_eq, Submodule.map_subtype_top]
    exact ⟨_, _, this, this, (r.trans (add_comm _ _)).ge⟩
  line := line
  unit J h d := isUnit_iff_ne_zero.trans (zero J h d)

theorem IsGalNum.of_field {ρ : MatRep K.toSubgroup ν k} {ℓ e : Marked p → ν → k} {D : Finset (Marked p) → k}
    (c : IsRegular A ρ S Z L₀) (hZ : Z.Nonempty) (line : ∀ q ∈ Ln, IsLine ρ S q (ℓ q) (e q))
    (zero : ∀ J : Finset _, ↑J ⊆ Ln → Distinct K J → (D J ≠ 0 ↔ SelmerCocycles₂ A ρ S L₀ ℓ J ≤ range (cobd ρ.lin)))
    (ratio : ∀ W : Finset _, ↑W ⊆ Ln → Distinct K W → ∀ h : W → _, (∀ j, h j ∈ Y A ρ S L₀ W) → ∀ J ⊆ W, ∀ J' ⊆ W,
      D J' * (of fun j => co K ℓ J W (h j)).det = D J * (of fun j => co K ℓ J' W (h j)).det) :
    IsGalNum A ρ S Z L₀ L₀ Ln ℓ e D where
  toIsGalUnit := .of_field c hZ line zero
  green W hW d J hJ hu := by
    refine ⟨fun y => ?_, fun h hh J' hJ' => ?_⟩
    · obtain ⟨h, hh, z, hz, e, hy⟩ := (c.acyclic ⟨fun q hq => line q (hW hq), d⟩ hJ
        ((zero J (fun _ h => hW (hJ h)) (d.mono hJ)).1 hu.ne_zero)).1 0 y
      have e : locs v h = -z := eq_neg_of_add_eq_zero_left (funext e)
      exact ⟨h, ⟨hh, (e ▸ neg_mem hz : locs v h ∈ L₀)⟩, hy⟩
    · rw [← ratio W hW d h (fun j => (hh j).1) J hJ J' hJ', show (of fun j => co K ℓ J W (h j)) = 1 by
        ext; simp [(hh _).2, one_eq_pi_single], det_one, mul_one]

omit [IsLocalRing R] in
theorem coordinates_eq_comp_sel (h) : co K ℓ J W h = sf K (Subtype.val : W → _) (fun q => ℓ q) h ∘ Charts.sel (J.subtype (· ∈ W)) := by
  ext q; by_cases hq : q.1 ∈ J <;> simp [co_apply, Charts.sel, hq]

omit [IsLocalRing R] in
theorem Y_bd (hv : IsReps K Z v) : Y A ρ S (Bd ρ v) W = ρ.selmerCocyclesTrivialOn A (lev K S W) Z :=
  Submodule.ext fun _ => and_congr_right fun h => Iff.trans ⟨fun H i => H i trivial, fun H i _ => H i⟩ (mem_trivialOn_iff h hv).symm

theorem IsGalNum.katz {E : ImagQuad p} (hp : p ≠ 2) (hs : Surjective (algebraMap R k)) (hZ : IsBalanced E K S Z)
    (hρ : ρ.IsRep A S) (hv : IsReps K Z v) (reg : ∀ w ∈ Z, localInv (ρ.base k).lin w = ⊥)
    (reg' : ∀ w ∈ S \ Z, localInv ((ρ.base k).tate A).lin w = ⊥) (line : ∀ q ∈ Ln, IsLine ρ S q (ℓ q) (e q))
    (hD : ∀ W : Finset _, ↑W ⊆ Ln → Distinct K W → ∃ u : Rˣ, ∀ J ⊆ W,
      D J = u * ρ.galVec A S Z (Subtype.val : W → _) (fun q => ℓ q) (Charts.sel (J.subtype (· ∈ W)))) :
    IsGalNum A ρ S Z (Bd ρ v) (Bd (ρ.base k) v) Ln ℓ e D := by
  have := IsLocalHom.of_surjective _ hs
  have cond : ∀ {R : Type} [CommRing R] [Algebra A R] {ρ : MatRep K.toSubgroup ν R}, ρ.IsRep A S → IsCond A ρ S Z (Bd ρ v) :=
    fun hρ => ⟨E.complex.mono hZ.le, hZ.level, hρ, hZ.stable, fun _ h => (hZ.upper h).1, hv,
      fun x hx i => let ⟨a, e⟩ := hx i trivial; e ▸ (hρ.isTate _).cobd_mem a, le_rfl⟩
  have h0 : ∀ {ρ : MatRep K.toSubgroup ν k} {v : Place p}, localInv ρ.lin v = ⊥ → ρ.lin.invariants = ⊥ :=
    fun h => eq_bot_iff.2 fun x hx => h.le fun g _ => hx g
  have lined : ∀ {W : Finset _}, ↑W ⊆ Ln → Distinct K W → ρ.Lined A E S Z (Subtype.val : W → _) fun q => ℓ q := fun hW d =>
    ⟨hp, hZ, hρ, AreLines.new ⟨fun q hq => line q (hW hq), d⟩, fun q => (line q (hW q.2)).line⟩
  have ne := E.nonempty_Pbar.mono hZ.lower
  obtain ⟨a, ha⟩ := E.P_nonempty
  refine ⟨⟨hs, ne, cond hρ, ⟨cond (hρ.base k), ?_, reg', h0 (reg _ ne.some_mem),
    h0 (reg' a ⟨hZ.level.pPlaces_subset (E.P_subset ha), fun h => (hZ.upper h).2 ha⟩)⟩,
    fun i y hy => ⟨0, zero_mem _, by rw [show y = 0 from (reg _ (hv.mem i)).le hy]; simp⟩,
    ⟨0, 0, by simp [Set.range_eq_empty]⟩, line, fun J hJ d => ?_⟩, fun W hW d J hJ hu => ?_⟩
  · have := finrank_Bd (ρ.base k) v
    rw [Finset.sum_eq_zero fun i _ => Submodule.finrank_eq_zero.2 (reg _ (hv.mem i))] at this
    rw [sum_pDeg_balanced hZ hv]; linarith
  · obtain ⟨u, hu⟩ := hD J hJ d
    have t := fun a => (IsScalarTower.algebraMap_apply A R k a).symm
    obtain ⟨u', hu'⟩ := (lined hJ d).galVec_map (algebraMap R k) (.id A) t
    rw [hu J le_rfl, Units.isUnit_units_mul, ← isUnit_map_iff (algebraMap R k), ← Units.isUnit_units_mul u', ← hu',
      isUnit_iff_ne_zero, ((lined hJ d).map (algebraMap R k) (.id A) t).galVec_ne_zero_iff reg, SelmerCocycles₂, Y_bd hv, SetLike.le_def]
    refine forall_congr' fun h => and_imp.symm.trans (imp_congr_left (and_congr_right' ?_))
    change _ ↔ co K (red k ℓ) J J h = 0
    rw [coordinates_eq_comp_sel, funext_iff]; rfl
  obtain ⟨u, eu⟩ := hD W hW d
  obtain ⟨M, -, vec, im⟩ := (lined hW d).exists_galMat
  rw [← vec] at eu
  rw [eu J hJ, Units.isUnit_units_mul] at hu
  obtain ⟨H, h1, h2, h3, h4⟩ := M.exists_basis _ hu
  simp only [Y_bd hv, coordinates_eq_comp_sel]
  refine ⟨fun y => ?_, fun h hh J' hJ' => ?_⟩
  · obtain ⟨h, hh, e⟩ := im.le ⟨H *ᵥ y, by simp [h1], rfl⟩
    have := congrArg (· *ᵥ y) h2
    simp only [← mulVec_mulVec, one_mulVec] at this
    exact ⟨h, hh, by rw [e]; exact this⟩
  rw [eu J hJ, eu J' hJ', mul_assoc, ← det_transpose]
  refine congrArg _ ((h4 _).trans (congrArg _ (congrArg _ (Matrix.ext fun i j => ?_))))
  obtain ⟨x, hx, e⟩ := im.ge ⟨h j, (hh j).1, rfl⟩
  have : H *ᵥ Pi.single j 1 = x := by rw [← (hh j).2, ← e]; exact h3 x hx
  rw [transpose_apply, of_apply, ← e, ← this, mulVec_single_one]; rfl

end ArtinSoluble.D.Cond
