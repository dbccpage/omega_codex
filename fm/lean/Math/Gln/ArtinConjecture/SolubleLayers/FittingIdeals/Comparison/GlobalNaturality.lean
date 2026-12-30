import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.GlobalModelMaps

noncomputable section
namespace ArtinSoluble.R.ModelComparison₂
open Matrix Function Lines IsLocalRing Setting Bundle

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : Slice D} (V : Small X) {B B' : D.Layer} {Q Q' : Finset D.Probe}
  {j : Relabel D}

namespace StdNat
variable {M : Type} [AddCommGroup M]

theorem relabel {I : Type} {A A' : Finset I} {v v' : I → D.GK → M} (hv : IsFn B.sub A v) (hv' : IsFn B'.sub A' v')
    (hB : B' ≤ B) (ab : B.Abelian) {g g' : D.GK} (hg : B.toGal g' = B.toGal g ^ j.exp B) (k : I) (i)
    (h : ∀ b, j.sgn i • v' k (j.pw (B'.lift b) * j.shift i) =
      j.sgn i • v k (j.pw (B.lift ((B.toGal g)⁻¹ * Layer.res hB b)) * j.shift i)) (x) : v' k x = v k (g'⁻¹ * x) := by
  obtain ⟨b, hb⟩ := (j.fibre B' i).surjective (B'.toGal x)
  refine (hv'.congr_gal k ?_).trans ((smul_left_cancel _ (h b)).trans (hv.congr_gal k ?_))
  · rw [← j.fibre_toGal, Layer.toGal_lift, hb]
  · rw [← j.fibre_toGal, Layer.toGal_lift, j.fibre_mul ab, ← j.res_fibre, hb]
    simp [hg]

theorem mv_pull {R : Type} [CommRing R] [Module R M] (hB : B' ≤ B) (g : D.GK) (z : B.Places Q → M) (w : B'.Places Q') :
    mvec (pullMat Q Q' R hB g) z w = if h : w.1.1 ∈ Q then z (⟨_, h⟩, (B.toGal g)⁻¹ * Layer.res hB w.2) else 0 := by
  simp only [mvec, pullMat, of_apply, ite_smul, one_smul, zero_smul]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨_, h⟩, (B.toGal g)⁻¹ * Layer.res hB w.2)
      (fun b _ hb => if_neg fun e => hb (Prod.ext (Subtype.ext e.1) e.2)) (by simp), if_pos ⟨rfl, rfl⟩]
  · exact Finset.sum_eq_zero fun b _ => if_neg (by rintro ⟨e, -⟩; exact h (e ▸ b.1.2))

variable [Module V.R M]

def gen : D.Probe ⊕ D.Probe → D.GK := Sum.elim Probe.τK Probe.φK

variable (B) in
def co (k : B.U.toSubgroup → ZMod p → M) (i : D.Probe ⊕ D.Probe) (b : B.Gal) : M :=
  mvec (V.ρ (B.lift b)⁻¹) (k (inK _ (B.lift b * gen i * (B.lift b)⁻¹ : D.GK))) 0

theorem row_gen (i : D.Probe ⊕ D.Probe) (z : ZMod p → M) : mvec (V.ρ (gen i)) z 0 = z 0 := by
  rcases i with q | q
  · rw [V.rep.unr (gen (.inl q)) ⟨q.w, q.notMem_pPlaces, q.isDeep.isTau.1.1⟩, matVec_one]
  · have := dot_mv (Pi.single 0 1) (V.ρ q.φK) z
    rw [V.row] at this
    simpa [dot_apply, Pi.single_apply, gen] using this

theorem co_conj {k : B.U.toSubgroup → ZMod p → M} (hk : ∀ x y, k (x * y) = k x + mvec (V.res B x) (k y)) (hB : B' ≤ B)
    (g : D.GK) {i} (hi : gen i ∈ B'.sub) (b) :
    co V B' (fun t => mvec (V.ρ g) (k (baseLayerConj hB g t))) i b = co V B k i ((B.toGal g)⁻¹ * Layer.res hB b) := by
  have hn : B.toGal (g⁻¹ * B'.lift b * (B.lift ((B.toGal g)⁻¹ * Layer.res hB b))⁻¹) = 1 := by
    rw [map_mul, map_mul, map_inv, map_inv, Layer.toGal_lift, ← Layer.res_toGal hB (B'.lift b), Layer.toGal_lift, mul_inv_cancel]
  unfold co
  generalize B.lift _ = l at hn ⊢
  generalize B'.lift b = l' at hn ⊢
  have m (l : D.GK) : ((l * gen i * l⁻¹ : D.GK) : 𝔾 p) ∈ B'.U.toSubgroup := B'.conj_mem _ (D.setting_le_conjugationFixedField l.2) _ hi
  rw [inK_of_mem (m l'), inK_of_mem (K := B.U.toSubgroup) (hB (m l))]
  beta_reduce
  let n : B.U.toSubgroup := ⟨_, B.toGal_eq_one.1 hn⟩
  set y : B.U.toSubgroup := ⟨_, hB (m l)⟩
  set y' := baseLayerConj hB g ⟨_, m l'⟩
  have e : y' * n = n * y := Subtype.ext (by simp [y, y', n, baseLayerConj, mul_assoc])
  have h := congrArg (fun z => mvec (V.ρ (l'⁻¹ * g)) (k z) 0) e
  have r1 : V.ρ (l'⁻¹ * g) * V.res B y' = V.ρ (gen i) * V.ρ (l'⁻¹ * g) := by
    rw [MatRep.pull_apply, ← map_mul, ← map_mul]; congr 1; exact Subtype.ext (by simp [y', baseLayerConj, mul_assoc])
  have r2 : V.ρ (l'⁻¹ * g) * V.res B n = V.ρ l⁻¹ := by
    rw [MatRep.pull_apply, ← map_mul]; congr 1; exact Subtype.ext (by simp [n, mul_assoc])
  simp only [hk, mv_add, Pi.add_apply, ← matVec_mul, r1, r2] at h
  rw [matVec_mul, row_gen, add_comm] at h
  rw [← matVec_mul, ← map_mul]
  exact add_left_cancel h

variable (B) in
def cos (P : Finset D.Probe) (k : B.U.toSubgroup → ZMod p → M) : B.Places P ⊕ B.Places P → M :=
  Sum.elim (fun w => co V B k (.inl w.1) w.2) fun w => co V B k (.inr w.1) w.2

variable {V} {Z : Set (Place p)} {I0 I I0' I' : Type} [Fintype I0] [Fintype I0'] {P P' : Finset D.Probe}

theorem mv_C (G : V.G B Q Z I0 I) (hP : P ⊆ Q) (x : _ → M) : mvec (G.C (incl B hP)) x = cos V B P (G.cocycleOfSolution x) :=
  G.mv_C x

theorem enlarge (G : V.G B Q Z I0 I) (G₁ : V.G B Q' Z I0' I') (h : B.Splits Q') (hQ : Q ⊆ Q') (hP : P ⊆ P') (hP' : P' ⊆ Q')
    {x : _ → M} (hx : mvec G.T.P.B x = 0) (hs : ∀ w : B.Places Q, w.1.1 ∉ P → mvec G.T.S x w = 0) :
    (∀ q ∈ Q', q ∉ P → ∀ b, co V B (G.cocycleOfSolution x) (.inl q) b = 0) ∧ ∃ x₁ : _ → M, mvec G₁.T.P.B x₁ = 0 ∧
      (∀ w : B.Places Q', w.1.1 ∉ P' → mvec G₁.T.S x₁ w = 0) ∧ mvec (G₁.C (incl B hP')) x₁ = cos V B P' (G.cocycleOfSolution x) := by
  have hc := G.coc_mem_globalCocycleFamily hx
  have un (w : B.Places Q') (hw : w.1.1 ∉ Q) : G.cocycleOfSolution x (inK _ (B.marked w.1 w.2).τ) = 0 := by
    have hd := Layer.marked_isDeep (h.split _ w.1.2) w.2
    rw [inK_of_mem hd.isTau.1.2]
    refine IsContCocycle.unr hc.1 _ ⟨_, ?_, hd.isTau.1.1⟩
    rintro (e | e)
    · exact hd.moving.not_mem_pPlaces e
    · obtain ⟨z, n, hn, e⟩ := Set.mem_iUnion.1 e
      obtain rfl := h.isReps.inj (incl B hQ z) w n hn e
      exact hw z.1.2
  have s0 : ∀ q ∈ Q', q ∉ P → ∀ b, co V B (G.cocycleOfSolution x) (.inl q) b = 0 := fun q hq' hp b => by
    by_cases hq : q ∈ Q
    · exact (G.mv_S x (⟨q, hq⟩, b)).symm.trans (hs _ hp)
    · exact (congrArg (fun z => mvec (V.ρ (B.lift b)⁻¹) z 0) (un (⟨q, hq'⟩, b) hq)).trans (by simp)
  obtain ⟨x₁, h1, -, h2⟩ := G₁.exists_cocycle_with_coordinates (Θ := fun w => w.1.1 ∈ P') (incl B hP') (c := G.cocycleOfSolution x)
    ⟨IsContCocycle.anti hc.1 (inertiaOff_anti (Set.union_subset_union_right _
      (Set.iUnion_subset fun z => Set.subset_iUnion_of_subset (incl B hQ z) subset_rfl))), fun w => by
      by_cases hq : w.1.1 ∈ Q
      · exact hc.2 (⟨_, hq⟩, w.2)
      · exact ⟨0, (map_zero _).trans (un w hq).symm⟩⟩
    (G.coc_mem_trivialOn hx) fun w hw => s0 _ w.1.2 (fun e => hw (hP e)) w.2
  rw [FunctorComplex.mulVec_Dq_eq_zero_iff] at h1
  exact ⟨s0, x₁, h1.1, h1.2, h2⟩

theorem sections {k : B.U.toSubgroup → ZMod p → M} (hk : ∀ x y, k (x * y) = k x + mvec (V.res B x) (k y)) (hB : B' ≤ B)
    (ab : B.Abelian) {g g' : D.GK} (hg : B.toGal g' = B.toGal g ^ j.exp B) (hP : P ⊆ P') (h' : B'.Splits P')
    (s0 : ∀ q ∈ P', q ∉ P → ∀ b, co V B k (.inl q) b = 0) {v v₁ v' : D.Probe ⊕ D.Probe → D.GK → M}
    (e : B.toFin P (j.fn v) = cos V B P k) (e₁ : B.toFin P' (j.fn v₁) = cos V B P' k)
    (e' : B'.toFin P' (j.fn v') = cos V B' P' fun t => mvec (V.ρ g) (k (baseLayerConj hB g t)))
    (f : IsFn B.sub (P.disjSum P) v) (f₁ : IsFn B.sub (P'.disjSum P') v₁) (f' : IsFn B'.sub (P'.disjSum P') v') :
    Agree P v v₁ ∧ v' = Bundle.act g' v₁ := by
  have rd {B : D.Layer} {P v} {k : B.U.toSubgroup → ZMod p → M} (e : B.toFin P (j.fn v) = cos V B P k) {i}
      (hi : i ∈ P.disjSum P) (b) : j.sgn i • v i (j.pw (B.lift b) * j.shift i) = co V B k i b := by
    rcases i with q | q
    · exact congrFun e (.inl (⟨q, by simpa using hi⟩, b))
    · exact congrFun e (.inr (⟨q, by simpa using hi⟩, b))
  have same (i) (hi : i ∈ P'.disjSum P') (h : ∀ b, j.sgn i • v i (j.pw (B.lift b) * j.shift i) = co V B k i b) (x) :
      v₁ i x = v i x := by
    simpa using relabel (j := j) f f₁ le_rfl ab (g := 1) (g' := 1) (by simp) i i (fun b => by rw [rd e₁ hi, h]; simp) x
  have old (i) (hi : i ∈ P.disjSum P) := same i (Finset.disjSum_mono hP hP hi) (rd e hi)
  refine ⟨⟨fun q x => ?_, fun q hq => old _ (by simpa)⟩, funext₂ fun i x => ?_⟩
  · by_cases hq : q ∈ P
    · exact old _ (by simpa) x
    have z := f.supp (.inl q) (by simpa)
    by_cases hq' : q ∈ P'
    · exact same _ (by simpa) (fun b => by rw [z, s0 q hq' hq, smul_zero]) x
    · rw [z, f₁.supp _ (by simpa)]
  · by_cases hi : i ∈ P'.disjSum P'
    · refine relabel f₁ f' hB ab hg i i (fun b => ?_) x
      rw [rd e' hi, rd e₁ hi, co_conj V hk]
      rcases i with q | q
      · exact q.τ_mem B'
      · exact (q.split_iff B').1 (h'.split q (by simpa using hi))
    · rw [f'.supp i hi, act_apply, f₁.supp i hi]

end StdNat

variable {V} [X.Principal] {S : Type} [CommRing S] [Algebra (Iwasawa X.Λ D.Γ) S] {f : Fin 5 → Iwasawa X.Λ D.Γ}
  {a a' : Dat X f} {Z Z' : Set (Place p)} {I0 I I0' I' : Type} [Fintype I0] [Fintype I0'] {G : V.G B Q Z I0 I}
  {G' : V.G B' Q' Z' I0' I'}
open StdNat

theorem Std.over_two (c : Std V S j G a) (c' : Std V S j G' a') (hB : B' ≤ B) (ab : B.Abelian) (ha : a ≤ a') {g g' : D.GK}
    (hg : B.toGal g' = B.toGal g ^ j.exp B) (φ : G.T.Hom G'.T) (hα : φ.α = pullMat Q Q' V.R hB g) (F y) :
    ∃ y', c'.c2 F y' = ((Glue.cubeMap ha g' (Glue.Coeff.id _)).app F).f 2 (c.c2 F y) ∧ y'.1 = mvec (V.toMatrixComplexHom S φ).φ2 y.1 := by
  let _ := V.mod (onFace_kill (uS X S) (algebraMap _ S ∘ f) F)
  have hP := Glue.probes_subset_of_le ha (le_refl F)
  obtain ⟨y', hy'⟩ : ∃ y' : supp S (Sum.elim (fun _ : Fin G'.T.P.m => False) fun w : B'.Places Q' => w.1.1 ∈ a'.faceIndexUnion F)
      (OnFace (uS X S) (algebraMap _ S ∘ f) F), y'.1 = Sum.elim (fun _ => 0) (mvec φ.α (y.1 ∘ .inr)) := by
    refine ⟨⟨Sum.elim (fun _ => 0) (mvec φ.α (y.1 ∘ .inr)), ?_⟩, rfl⟩
    rintro (k | w) hw
    · rfl
    · rw [Sum.elim_inr, hα, mv_pull]
      exact dite_eq_right_iff.2 fun h => y.2 _ fun e => hw (hP e)
  refine ⟨y', Subtype.ext (funext₂ fun q x => ?_), hy'.trans ((φ.φ2_elim _).symm.trans (congrArg (mvec φ.φ2) ?_))⟩
  · have f1 : IsFn B.sub (a.faceIndexUnion F) (Subtype.val (c.c2 F y)) := IsFn.mono (c.c2 F y).2 c.N.ge subset_rfl
    have f2 : IsFn B'.sub (a'.faceIndexUnion F) (Subtype.val (c'.c2 F y')) := IsFn.mono (c'.c2 F y').2 c'.N.ge subset_rfl
    by_cases hq : q ∈ a'.faceIndexUnion F
    · refine relabel f1 f2 hB ab hg q (.inl q) (fun b => (c'.std2 F y' (⟨q, c'.sub F hq⟩, b)).trans ?_) x
      rw [hy', Sum.elim_inr, hα, mv_pull]
      split_ifs with h
      · exact (c.std2 F y _).symm
      · rw [f1.supp q fun e => h (c.sub F e)]; exact (zsmul_zero (j.sgn (.inl q) : ℤ)).symm
    · exact (f2.supp q hq x).trans (f1.supp q (fun e => hq (hP e)) _).symm
  · funext k
    rcases k with k | k
    · exact (y.2 (.inl k) id).symm
    · rfl

theorem Std.over (c : Std V S j G a) (c' : Std V S j G' a') (h : B.Splits Q)
    (h' : B'.Splits Q') (hB : B' ≤ B) (hQ : Q ⊆ Q') (ab : B.Abelian) (ha : a ≤ a') (hW : a.W = a'.W) {g g' : D.GK}
    (hg : B.toGal g' = B.toGal g ^ j.exp B) (φ : G.T.Hom G'.T) (hθ : ∀ x, φ.θ (G'.path x) = G.path (baseLayerConj hB g x))
    (hA : ∀ x, φ.A x = V.ρ g) (hα : φ.α = pullMat Q Q' V.R hB g) {a₁ : Dat X f} {I0₁ I₁ : Type} [Fintype I0₁]
    {G₁ : V.G B Q' Z I0₁ I₁} (c₁ : Std V S j G₁ a₁) (hW₁ : a₁.W = a.W) (hQ₁ : a₁.Q = a'.Q) :
    c.toCmp.Over c'.toCmp (V.toMatrixComplexHom S φ) (Glue.cubeMap ha g' (Glue.Coeff.id _)) := by
  refine ⟨fun F x => ?_, c.over_two c' hB ab ha hg φ hα⟩
  have kill := onFace_kill (uS X S) (algebraMap _ S ∘ f) F
  let _ := V.mod kill
  have hP := Glue.probes_subset_of_le ha (le_refl F)
  have hp : a₁.faceIndexUnion F = a'.faceIndexUnion F := by rw [Glue.Datum.faceIndexUnion, hQ₁]; rfl
  have hx : mvec G.T.P.B x.1 = 0 := funext fun k => x.2 (.inl k) id
  obtain ⟨y', -, hy'⟩ := c.over_two c' hB ab ha hg φ hα F ⟨mvec (V.mat3 S G.T).D1 x.1, x.2⟩
  obtain ⟨x', -, hx'⟩ : ∃ x', c'.c1 F x' = c'.c1 F x' ∧ x'.1 = mvec (V.toMatrixComplexHom S φ).φ1 x.1 :=
    ⟨⟨_, fun k hk => (congrFun (((V.toMatrixComplexHom S φ).comm1 kill x.1).trans hy'.symm) k).trans (y'.2 k hk)⟩, rfl, rfl⟩
  obtain ⟨s0, z, z1, z2, z3⟩ := enlarge (P := a.faceIndexUnion F) G G₁ (h'.mono hB) hQ (hP.trans hp.ge) (c₁.sub F) hx
    fun w hw => x.2 (.inr w) hw
  obtain ⟨v₁, m₁, e₁⟩ : ∃ v₁ : _ → _ → OnFace (uS X S) (algebraMap _ S ∘ f) F, a₁.W.IsAdicSection a₁.N (a₁.faceIndexUnion F) v₁ ∧
      B.toFin (a₁.faceIndexUnion F) (j.fn v₁) = cos V B (a₁.faceIndexUnion F) (G.cocycleOfSolution x.1) :=
    ⟨_, (c₁.c1 F ⟨z, Sum.forall.2 ⟨fun k _ => congrFun z1 k, z2⟩⟩).2, (c₁.std1 F _).trans z3⟩
  rw [hp] at e₁
  rw [hp, hW₁, c₁.N] at m₁
  have hc : G'.cocycleOfSolution x'.1 = fun t => mvec (V.ρ g) (G.cocycleOfSolution x.1 (baseLayerConj hB g t)) := funext fun t => by
    rw [hx']
    exact (φ.ev_φ1 hx _).trans (by rw [hA, hθ]; rfl)
  obtain ⟨ag, e⟩ := sections (V := V) (k := G.cocycleOfSolution x.1) (IsContCocycle.mul (G.coc_mem_globalCocycleFamily hx).1) hB ab hg hP (h'.subset (c'.sub F))
    (fun q hq => s0 q (c'.sub F hq)) ((c.std1 F x).trans (mv_C G (c.sub F) x.1)) e₁
    ((c'.std1 F x').trans ((mv_C G' (c'.sub F) x'.1).trans (congrArg _ hc)))
    ((IsAdicSection.isFn (c.c1 F x).2).mono c.N.ge subset_rfl) m₁.isFn ((IsAdicSection.isFn (c'.c1 F x').2).mono c'.N.ge subset_rfl)
  exact ⟨x', Subtype.ext (e.trans (Glue.secMap_eq ha le_rfl g' LinearMap.id ((Glue.Coeff.bar _ f S).lives F) (c.c1 F x)
    ((m₁.mono le_rfl c.N.le).act g') (ag.act g')).symm), hx'⟩

end ArtinSoluble.R.ModelComparison₂
