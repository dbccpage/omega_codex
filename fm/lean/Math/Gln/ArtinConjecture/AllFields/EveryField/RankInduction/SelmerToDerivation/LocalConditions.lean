import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SelmerToDerivation.TangentSolution
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.SelmerFromLinking.Rescaling
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.SelmerToDerivation
open ArtinSoluble Gal Gal.Det ArtinAllFieldsProofs.TwoBlockLinking ArtinAllFieldsProofs.BlockSelmerTransfer
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {S T : D.K.Lev} {n c k : ℕ} {A K : Type} [CommRing A] [Field K] [Algebra O K] [Algebra A K]

abbrev last : EntryCentralTwistIndex n := .inr (.inr ())

theorem coord_eq (w : EntryCentralTwistIndex n → K) : coord (algebraPart w, w last) = w := by funext a; rcases a with _ | _ | _ <;> rfl

theorem lin_eq {G : Type} [Group G] (R : G →* MatrixVectorAlgebra n K) (g w) : (adjointTwistRep R).lin g w = coord (R g * algebraPart w * Ring.inverse (R g), w last) := by
  let c : MatrixVectorAlgebra n K × K →ₗ[K] EntryCentralTwistIndex n → K := ⟨⟨coord, fun _ _ => by funext a; rcases a with _ | _ | _ <;> rfl⟩, fun _ _ => by funext a; rcases a with _ | _ | _ <;> rfl⟩
  conv_lhs => rw [← coord_eq w]
  refine ArtinAllFieldsProofs.ComplementaryBlockProjection.matOf_mulVec_c c basisV ⊤ (fun _ => trivial) (fun b => funext fun a => ?_) (fun _ _ _ _ e => congrArg (fun w => (algebraPart w, w last)) e)
    (ArtinAllFieldsProofs.ComplementaryBlockProjection.adLin (R g)) (q := (algebraPart w, w last)) trivial
  rcases a with ⟨i, l⟩ | j | u <;> rcases b with ⟨i', l'⟩ | j' | u' <;> simp [c, coord, basisV, MatrixVectorAlgebra.e, MatrixVectorAlgebra.z, Matrix.single_apply, Pi.single_apply, eq_comm]

theorem lin_last {G : Type} [Group G] (R : G →* MatrixVectorAlgebra n K) (g w) : (adjointTwistRep R).lin g w last = w last := congrFun (lin_eq R g w) _

theorem lin_part {G : Type} [Group G] (R : G →* MatrixVectorAlgebra n K) (g w) : algebraPart ((adjointTwistRep R).lin g w) * R g = R g * algebraPart w := by
  rw [lin_eq]; exact Ring.inverse_mul_cancel_right _ (R g * algebraPart w) (isUnit_rep R g)

theorem of_selmer {σ : Type} {v : σ → Place p} (r : IsReps D.K.G T.set v) {R : D.K.G →* MatrixVectorAlgebra n K} (ct : IsCont A R) (unr : ∀ g ∈ inertiaOff D.K.G S.set, R g = 1) {h Z}
    (c : h ∈ MatRep.cocycles A (adjointTwistRep R) T.set) (l : ∃ x ∈ selmerLocalCondition (K := D.K.G) (A₀ := A) v (adjointTwistRep R) (pPlaces p) Z {w | w ∉ S}, ∀ i, (x i).1 = Tate.loc (v i) h) :
    Moves S A R (fun g => algebraPart (h g) * R g) ∧ (∀ a b, h (a * b) last = h a last + h b last) ∧ (∀ g ∈ inertiaOff D.K.G S.set, h g last = 0) ∧
      (∀ w : WildPrime D.K, ∃ b, ∀ g : Dec w.1, algebraPart (h g) * R g = R g * b - b * R g ∧ h g last = 0) ∧
      ∀ w ∈ T.primes, (∀ u, D.K.prime u = w → u ∈ Z) → ∀ g ∈ Dec w, h g last = 0 := by
  obtain ⟨x, l, e⟩ := l
  replace l (i) := l i
  simp only [e] at l
  have sur {w} (m : w ∈ T.set) : ∃ (i : σ) (s : D.K.G), s.1 • v i = w := have ⟨i, s, a, b⟩ := r.surj w m; ⟨i, ⟨s, a⟩, b⟩
  have mv (s g : D.K.G) (b) (e : h (s⁻¹ * g * s) = (adjointTwistRep R).lin (s⁻¹ * g * s) b - b) :
      h g = (adjointTwistRep R).lin g ((adjointTwistRep R).lin s b - h s) - ((adjointTwistRep R).lin s b - h s) := by
    have := c.mul s (s⁻¹ * g * s)
    rw [e, map_sub, ← Module.End.mul_apply, ← map_mul, show s * (s⁻¹ * g * s) = g * s by group, c.mul, map_mul, Module.End.mul_apply] at this
    rw [map_sub]; linear_combination this
  have add (a b) : h (a * b) last = h a last + h b last := by rw [c.mul, Pi.add_apply, lin_last]
  have z : ∀ g ∈ inertiaOff D.K.G S.set, h g = 0 := by
    rintro g ⟨w, o, m⟩
    by_cases t : w ∈ T.set; swap; exact c.unr g ⟨w, t, m⟩
    have u := unr g ⟨w, o, m⟩
    obtain ⟨i, s, rfl⟩ := sur t
    rw [Place.mem_I_smul] at m
    rw [mv s g 0 (((l i).2.2 (fun a => o (S.isLevel.stable _ s.2 _ a)) ⟨_, (v i).I_le_D m, (s⁻¹ * g * s).2⟩ m).trans (by rw [map_zero, sub_zero])), lin_eq R g, u,
      Ring.inverse_one, one_mul, mul_one, coord_eq, sub_self]
  refine ⟨⟨fun a b => ?_, (isCont_iff_components.2 ⟨fun i l => c.cont.apply _, fun j => c.cont.apply _⟩).mul ct, fun g o => ?_⟩, add, fun g o => congrFun (z g o) _, fun w => ?_, fun w t z g m => ?_⟩
  · rw [c.mul, show ∀ a b : EntryCentralTwistIndex n → K, algebraPart (a + b) = algebraPart a + algebraPart b from fun _ _ => rfl, map_mul, ← mul_assoc, add_mul, lin_part, add_mul, mul_assoc (R a)]
  · rw [z g o]; exact zero_mul (R g)
  · obtain ⟨i, s, e⟩ := sur (T.isLevel.pPlaces_subset w.2)
    obtain ⟨b, q⟩ := (l i).1 (by simpa [Wild, ← e, Place.smul_mem_pPlaces] using w.2)
    refine ⟨algebraPart ((adjointTwistRep R).lin s b - h s), fun g => ?_⟩
    rw [mv s g b (congrFun q ⟨(s⁻¹ * g * s : D.K.G), Place.mem_D_smul.1 (by rw [e]; exact g.2), Subtype.prop _⟩).symm, Pi.sub_apply, lin_last, sub_self, ← lin_part, ← sub_mul]
    exact ⟨rfl, rfl⟩
  obtain ⟨i, s, e⟩ := sur (T.mem_primes.1 t)
  have q : h (s⁻¹ * g * s) last = 0 := (l i).2.1 (z _ ((D.K.prime_eq_iff.2 ⟨s, s.2, e⟩).symm.trans (D.K.prime_place w)))
    ⟨(s⁻¹ * g * s : D.K.G), Place.mem_D_smul.1 (by rw [e]; exact m), Subtype.prop _⟩
  rwa [add, add_comm, ← add, mul_inv_cancel_left] at q

variable (C : Cut n)

theorem block_joinTwoBlocks (a b) : bl (Summands₂.cut_le C) (joinTwoBlocks (R := K) C a b) = a ∧ bl (Summands₂.cut_le' C) (joinTwoBlocks C a b) = b :=
  ((qB_coord_eq_iff_intervalBlock C _ 0 a b).1 rfl).imp_right (·.trans (by simp))

theorem join_comm {x : MatrixVectorAlgebra n K} (h : x.y.IsDiag) {a b} (ha : bl (Summands₂.cut_le C) x * a = a * bl (Summands₂.cut_le C) x) (hb : bl (Summands₂.cut_le' C) x * b = b * bl (Summands₂.cut_le' C) x) :
    x * joinTwoBlocks C a b = joinTwoBlocks C a b * x := by
  rw [← (block_joinTwoBlocks C a b).1, comm_iff (a := bl (Summands₂.cut_le C) x) (h.submatrix (Summands₂.sh_inj (Summands₂.cut_le C)))] at ha
  rw [← (block_joinTwoBlocks C a b).2, comm_iff (a := bl (Summands₂.cut_le' C) x) (h.submatrix (Summands₂.sh_inj (Summands₂.cut_le' C)))] at hb
  have oth {i} (o : ¬ InCutBlock C i) : ∃ l : Fin (C.k' + 1), sh C.c' l = i := by
    have := C.sum
    apply Summands₂.sh_surj (Summands₂.cut_le' C) <;> cases e : C.first <;> simp only [InCutBlock, Cut.c, Cut.c', e, cond_true, cond_false] at o ⊢ <;> omega
  refine (comm_iff h).2 fun i l => ?_
  by_cases o : InCutBlock C i <;> by_cases q : InCutBlock C l
  · obtain ⟨i, rfl⟩ := Summands₂.sh_surj (Summands₂.cut_le C) i o.1 o.2
    obtain ⟨l, rfl⟩ := Summands₂.sh_surj (Summands₂.cut_le C) l q.1 q.2
    exact ha i l
  · simp [joinTwoBlocks, o, q]
  · simp [joinTwoBlocks, o, q]
  obtain ⟨i, rfl⟩ := oth o
  obtain ⟨l, rfl⟩ := oth q
  exact hb i l

variable {f : 𝒰 O D.K n →ₐ[O] K} (h : IsSolutionAtZero S f.toRingHom)
include h

theorem IsSolutionAtZero.exists_gap (le : c + k ≤ n) {d} (hd : d ∈ LocallyFixedTangents S (f.comp (subMap O D.K n c k))) {v : WildPrime D.K} {b} (x : ∀ g : Dec v.1, bl le (lx f g * b - b * lx f g) = lx d g) :
    ∃ a, (∀ g, bl le (lc f v g) * a = a * bl le (lc f v g)) ∧ ∀ β, bl le β = a → bl le (lj f v * β - b * lj f v) = lj d v := by
  have u : IsUnit (bl le (lj f v)) := ((inv_j v).unit f.toRingHom).map _
  obtain ⟨a, e⟩ := u.dvd (a := lj d v + bl le b * bl le (lj f v))
  rw [← eq_sub_iff_add_eq] at e
  simp only [map_sub, map_mul] at x ⊢
  refine ⟨a, fun g => (frame_iff (x := bl le (lx f g)) u ?_ (bl le b) a).1 ?_, fun β q => by rw [q, e]⟩
  · rw [← map_mul, ← map_mul]; exact congrArg _ (h.frame v g)
  rw [x, ← e, ← show _ = bl le (lx f g) from h.sub_x le g, ← show _ = bl le (lj f v) from h.sub_j le v, ← show _ = bl le (lc f v g) from h.sub_c le v g]
  exact IsSolutionAtZero.tan_frame (f := f.comp (subMap O D.K n c k)) (h.sub le) hd v g

theorem IsSolutionAtZero.exists_join (ct : ∀ a : ElementCoordinate n, IsCont A fun g => a.val (((uS O D.K n).map f).x g)) (s : Sep S f)
    (comm : ∀ v : TamePrime D.K, v.1 ∈ S.primes → tau v.1 * frob v.1 = frob v.1 * tau v.1) (dg : ∀ v g, (lc f v g).y.IsDiag) (w : f (uS O D.K n).w = 0)
    {d₁ d₂} (h₁ : d₁ ∈ LocallyFixedTangents S (f.comp (C.constituentSubMap O _))) (h₂ : d₂ ∈ LocallyFixedTangents S (f.comp (C.other O _))) {y : D.K.G → EntryCentralTwistIndex n → K}
    (m : Moves S A (lx f) fun g => algebraPart (y g) * lx f g) (unr : ∀ g ∈ inertiaOff D.K.G S.set, y g last = 0)
    (wild : ∀ v : WildPrime D.K, ∃ b, ∀ g : Dec v.1, algebraPart (y g) * lx f g = lx f g * b - b * lx f g ∧ y g last = 0)
    (q : ∀ g, twoBlockCoordMap C (y g) = twoBlockCoordMap C (coord (joinTwoBlocks C (tangentCocycle ((uS O D.K C.k).map (f.comp (C.constituentSubMap O _))) ((uS O D.K C.k).map d₁) g)
      (tangentCocycle ((uS O D.K C.k').map (f.comp (C.other O _))) ((uS O D.K C.k').map d₂) g), 0))) :
    ∃ T, IsTanSol A S ((uS O D.K n).map f) T ∧ ∀ d ∈ LocallyFixedTangents S f, (uS O D.K n).map d = T →
      (uS O D.K C.k).map (fun r => d (C.constituentSubMap O _ r) - d₁ r) = (uS O D.K C.k).map (fun _ => 0) ∧
      let P := (uS O D.K C.k').map (f.comp (C.other O _))
      (uS O D.K C.k').map (fun r => d (C.other O _ r) - d₂ r) = { P.tw (y · last) with j := fun v => scalarTwistElement 0 (P.j v) } := by
  choose u e using C.other_sub (O := O) (D := D)
  simp only [sub_eq_iff_eq_add] at e
  rw [show f.comp (C.other O D.K) = f.comp (subMap O D.K n C.c' C.k') from AlgHom.ext fun r => by simp [e, w]] at h₂ q ⊢
  replace q (g) := (qB_coord_eq_iff_intervalBlock C _ _ _ _).1 ((congrArg _ (coord_eq _)).trans (q g))
  have coc {c k} (le : c + k ≤ n) {d} (hd : d ∈ LocallyFixedTangents S (f.comp (subMap O D.K n c k))) (g) :
      tangentCocycle ((uS O D.K k).map (f.comp (subMap O D.K n c k))) ((uS O D.K k).map d) g * bl le (lx f g) = lx d g :=
    (congrArg _ (h.sub_x le g).symm).trans (IsSolutionAtZero.tangentCocycle_mul_eq (f := f.comp (subMap O D.K n c k)) (h.sub le) hd g)
  have x₁ (g) : bl (Summands₂.cut_le C) (algebraPart (y g) * lx f g) = lx d₁ g := by rw [map_mul, show bl _ (algebraPart (y g)) = _ from (q g).1, coc _ h₁]
  have x₂ (g) : bl (Summands₂.cut_le' C) (algebraPart (y g) * lx f g) = lx d₂ g + y g last • bl (Summands₂.cut_le' C) (lx f g) := by
    rw [map_mul, show bl _ (algebraPart (y g)) = _ from (q g).2, add_mul, coc _ h₂, smul_one_mul]
  choose b cb wild using wild
  choose a₁ c₁ j₁ using fun v => h.exists_gap (Summands₂.cut_le C) h₁ (v := v) (b := b v) fun g => by rw [← cb, x₁]
  choose a₂ c₂ j₂ using fun v => h.exists_gap (Summands₂.cut_le' C) h₂ (v := v) (b := b v) fun g => by rw [← cb, x₂, wild, zero_smul, add_zero]
  obtain ⟨T, t, k⟩ := h.exists_tanSol ct s comm m (j := fun v => lj f v * joinTwoBlocks C (a₁ v) (a₂ v) - b v * lj f v) fun v g => by
    rw [cb]; exact (frame_iff ((inv_j v).unit f.toRingHom) (h.frame v g) _ _).2 (join_comm C (dg v g) (c₁ v g) (c₂ v g))
  refine ⟨T, t, fun d hd eq => ?_⟩
  obtain ⟨x, j⟩ := k d hd eq
  have z {k} (g : El k K) : scalarTwistElement 0 g = ⟨0, 0⟩ := by ext <;> simp [scalarTwistElement]
  constructor
  · refine (h.sub_tw hd s (ψ := 0) (fun _ _ => rfl) (fun _ _ => rfl) (Summands₂.cut_le C) h₁ (fun g => by rw [x, x₁]; simp) fun v => j ▸ j₁ v _ (block_joinTwoBlocks ..).1).trans ?_
    ext <;> simp [Sol.tw, Par.tw, z, twChart]
  have dw : d (uS O D.K n).w = 0 := hd.2 _ (.inr ⟨_, toLoc_X (.par .w)⟩)
  simp only [z, e, map_add, hd.1, w, dw, zero_mul, mul_zero, zero_add]
  exact h.sub_tw hd s unr wild (Summands₂.cut_le' C) h₂ (x ▸ x₂) fun v => j ▸ j₂ v _ (block_joinTwoBlocks ..).2

end ArtinAllFields.EF.RankInduction₂.SelmerToDerivation
