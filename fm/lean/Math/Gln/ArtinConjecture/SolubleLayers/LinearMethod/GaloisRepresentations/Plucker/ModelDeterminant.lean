import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.GaloisForms.Defs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.GaloisNumbers
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Rep.PluckerModels
open Matrix Lines
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {A R N ν ι κ m n m' n' : Type} [CommRing A] [CommRing R] [Algebra A R]
  [AddCommGroup N] [Module R N] [Fintype ν] [DecidableEq ν] [Fintype n] [Fintype n']
  {S T Z : Set (Place p)} {Q : ι → Marked p} {W : MatRep K.toSubgroup ν R} {ℓ : ι → ν → R} {z z' : Place p}
  {D : Matrix m n R} {u : Place p × Place p → Matrix ν n R}

variable (W) in
def Closed (c : Chain K R ν) : Prop := (c.sum fun g a => a ᵥ* (W g - 1)) = 0

theorem closed_of_mem {c} (h : c ∈ cycles W) : Closed W c :=
  (Submodule.span_le (p := LinearMap.ker (Finsupp.lsum R fun g => (W g - 1).vecMulLinear))).2 (by rintro _ ⟨_, _, k⟩; exact k.zero) h

theorem closed_single {g} {l : ν → R} (h : l ᵥ* W g = l) : Closed W (.single g l) := by
  simp [Closed, vecMul_sub, h]

variable (u z) in
def row (c : Chain K R ν) : n → R := c.sum fun g a => a ᵥ* u (z, g • z)

@[simp] theorem row_single (g : K.toSubgroup) (l : ν → R) : row z u (.single g l) = l ᵥ* u (z, g • z) := by simp [row]

theorem dot_row (c : Chain K R ν) (x : n → N) : dot (row z u c) x = c.sum fun g a => dot a (mvec (u (z, g • z)) x) := by
  simp [row, Finsupp.sum, dot_matVec]

theorem row_map {R' : Type} [CommRing R'] (f : R →+* R') (c : Chain K R ν) :
    row z (fun t => (u t).map f) (c.map f) = f ∘ row z u c := by
  rw [row, Chain.map, Finsupp.sum_mapRange_index (by simp)]
  ext j; simp [row, Finsupp.sum, f.map_vecMul]

theorem mvec_submatrix_id (f : n' ≃ n) (D : Matrix m n R) (x : n' → N) : mvec (D.submatrix id f) x = mvec D (x ∘ f.symm) :=
  funext fun i => Fintype.sum_equiv f _ _ (by simp)

variable (D u z) in
structure Reads (e : m ⊕ κ ≃ n) (c : κ → Chain K R ν) (F : Matrix n n R) : Prop where
  inl : ∀ i, F (e (.inl i)) = D i
  inr : ∀ (N : Type) [AddCommGroup N] [Module R N] (x : n → N), mvec D x = 0 → ∀ k,
    dot (F (e (.inr k))) x = dot (row z u (c k)) x

variable [Fintype κ] [DecidableEq κ]

theorem factor (hZ : IsStable K Z) (M M' : GModel A W T Z κ) :
    ∃ r, ∀ c : {c : κ → _ // ∀ k, Closed W (c k)}, M'.det c = r * M.det c := by
  have a : IsSymbol A (W.tensor _) _ Z fun t => mvec (M.u t) (RowCoker.gen M.B) := (M.presents _).mapsTo (RowCoker.rel M.B)
  obtain ⟨y, hy, k : (fun t => mvec (M'.u t) y) = fun t => mvec (M.u t) (RowCoker.gen M.B)⟩ := (M'.presents _).surjOn a
  obtain ⟨r, hr⟩ := DetForm.exists_factor_of_span M.B M'.B y hy (top_unique (M.presents.span_univ.ge.trans (Submodule.span_le.2 (by
    rintro _ ⟨t, i, rfl⟩
    rw [← RowCoker.matVec_gen, ← congrFun k t]
    exact (Submodule.mem_span_range_iff_exists_fun R).2 ⟨_, rfl⟩))))
  refine ⟨r, fun c => hr _ _ (funext fun i => ?_)⟩
  change dot (row M.z M.u (c.1 i)) (RowCoker.gen M.B) = dot (row M'.z M'.u (c.1 i)) y
  generalize hb : (fun t => mvec (M.u t) (RowCoker.gen M.B)) = b at a k
  have e (g : K.toSubgroup) : b (M'.z, g • M'.z) = b (M.z, g • M.z) + (W.tensor _ g (b (M.z, M'.z)) - b (M.z, M'.z)) := by
    rw [a.cocycle_eq (stable hZ) M'.mem M.mem, a.eq_sub M'.mem M.mem (stable hZ g _ M.mem)]; abel
  simp only [dot_row, congrFun k, congrFun hb, e, map_add, Finsupp.sum_add, left_eq_add]
  simpa [Finsupp.sum, dot_matVec, vecMul_sub] using congrArg (dot · (b (M.z, M'.z))) (c.2 i)

theorem unique [IsLocalRing R] (hZ : IsStable K Z) (M M' : GModel A W T Z κ) :
    ∃ v : Rˣ, ∀ c, (∀ k, Closed W (c k)) → M.det c = v * M'.det c :=
  (DetForm.exists_unit (factor hZ M' M) (factor hZ M M')).imp fun _ h c k => h ⟨c, k⟩

variable [Fintype m] [DecidableEq n]

theorem exists_model (P : Presents (W.H1 A T Z) D u) (hz : z ∈ Z) (e : m ⊕ κ ≃ n) :
    ∃ M : GModel A W T Z κ, ∀ c F, Reads z D u e c F → M.det c = F.det := by
  have f := (Fintype.equivFin m).symm
  let g := (f.sumCongr (.refl κ)).trans e
  refine ⟨⟨z, hz, _, _, _, P.reindex f g⟩, fun c F h => ?_⟩
  obtain ⟨H, hH⟩ := DetForm.exists_eq_mul (B := D.submatrix f g)
    (A := F.submatrix (fun k => e (.inr k)) g - .of fun k => row z (fun t => (u t).submatrix id g) (c k)) (by
      have hx := DetForm.act_univ_self (D.submatrix f g)
      generalize DetForm.univ (D.submatrix f g) = x at hx
      rw [DetForm.act_sub, sub_eq_zero]; funext k
      change mvec (F.submatrix id g) x (e (.inr k)) = dot (row z (fun t => (u t).submatrix id g) (c k)) x
      simp only [dot_row, mvec_submatrix_id]
      rw [← dot_row]
      exact h.inr _ _ (mvec_submatrix_id g D x ▸ funext (f.surjective.forall.2 (congrFun hx))) k)
  refine (DetForm.det_add_mul (D.submatrix f g) (.of fun k => row z (fun t => (u t).submatrix id g) (c k)) H).symm.trans ?_
  rw [← hH, sub_add_cancel, ← det_submatrix_equiv_self g F]
  congr 1; ext (i | i) j
  exacts [(congrFun (h.inl _) _).symm, rfl]

theorem det_eq [IsLocalRing R] (hZ : IsStable K Z) (M : GModel A W T Z κ) (P : Presents (W.H1 A T Z) D u) (hz : z ∈ Z)
    (e : m ⊕ κ ≃ n) : ∃ v : Rˣ, ∀ c, (∀ k, Closed W (c k)) → ∀ F, Reads z D u e c F → M.det c = v * F.det := by
  obtain ⟨M', h⟩ := exists_model P hz e
  exact (unique hZ M M').imp fun v hv c hc F r => h c F r ▸ hv c hc

theorem exists_block (hZ : IsStable K Z) (M : GModel A W T Z κ) {T' Z' : Set (Place p)} (h : Z ⊆ Z') {C} {E : Matrix n n R} {u}
    (P : Presents (W.H1 A T' Z') (fromBlocks M.B 0 C E) u) (hu : ∀ t ∈ Z ×ˢ Z, u t = fromCols (M.u t) 0) :
    ∃ M' : GModel A W T' Z' κ, ∀ c, M'.det c = E.det * M.det c := by
  refine (exists_model (κ := κ) P (h M.mem) ((Equiv.sumAssoc ..).trans (((Equiv.refl _).sumCongr (.sumComm ..)).trans
    (Equiv.sumAssoc ..).symm))).imp fun M' k c => ?_
  rw [k c (fromBlocks (fromRows M.B (.of fun k => row M.z M.u (c k))) 0 C E), det_fromBlocks_zero₁₂, mul_comm]
  · rfl
  refine ⟨by rintro (i | i) <;> rfl, fun N _ _ x _ k => ?_⟩
  simp only [dot_row, fun g => hu (M.z, _) ⟨M.mem, stable hZ g _ M.mem⟩, cols_zero]
  rw [← dot_row]; simp [dot_apply]

theorem exists_mul (hZ : IsStable K Z) (M : GModel A W T Z κ) {v : R} (hv : IsUnit v) :
    ∃ M' : GModel A W T Z κ, ∀ c, M'.det c = v * M.det c := by
  suffices P : Presents (W.H1 A T Z) (fromBlocks M.B 0 0 (.of fun _ _ : Unit => v)) fun t => fromCols (M.u t) 0 by
    simpa using exists_block hZ M subset_rfl P fun _ _ => rfl
  intro N _ _ _ _
  have key (x : _ → N) : mvec (fromBlocks M.B 0 0 (.of fun _ _ : Unit => v)) x = 0 ↔ mvec M.B (x ∘ .inl) = 0 ∧ x (.inr ()) = 0 := by
    rw [← fromRows_fromCols_eq_fromBlocks, rows_eq_zero, cols_zero]; simp [mvec, hv.smul_eq_zero]
  simp only [key, cols_zero]
  refine (M.presents N).comp (f := (· ∘ Sum.inl)) ⟨fun _ a => a.1, fun x a y b c => ?_, fun x a => ⟨Sum.elim x 0, ⟨a, rfl⟩, rfl⟩⟩
  ext (j | j)
  exacts [congrFun c j, a.2.trans b.2.symm]

theorem shrink [IsNoetherianRing A] (P : Presents (W.H1 A (S ∪ primes K Q) Z) D u) (hZ : IsStable K Z) (hz : z ∈ Z) (hW : W.IsRep A S)
    (hQ : IsNew K S Q) (hℓ : ∀ i, IsLineMat 1 (W (inK K (Q i).φ)) (ℓ i) 0 0) :
    Presents (W.H1 A S Z) (fromRows D (.of fun i => ℓ i ᵥ* u (z, inK K (Q i).τ • z))) u := by
  intro N _ _ _ _
  simp only [rows_eq_zero]
  have st := stable hZ
  have t (i) := τ_mem_inertiaOff (hQ.deep i) (hQ.not_mem i)
  refine ⟨fun x hx => ?_, (P N).injOn.mono fun _ a => a.1, fun b (a : IsSymbol ..) => ?_⟩
  · have a : IsSymbol A (W.tensor N) _ Z fun t => mvec (u t) x := (P N).mapsTo hx.1
    have hπ : ∀ g ∈ inertiaOff K.toSubgroup S, ∀ x, W.tensor N g x = x := fun g hg x => by simp [hW.unr g hg]
    have c := Lines.lower (a.cocycle st hz) hπ fun w hw hwS => (Set.mem_iUnion.1 (hw.resolve_left hwS)).elim fun i hi =>
      ⟨_, hQ.deep i, hQ.not_mem i, hi, (isBlock_tensor (hℓ i)).ker_inj _ ((dot_matVec ..).trans (hx.2 i)) (by
        simpa [hW.unr _ (t i), sub_eq_zero] using (rel (a.cocycle st hz) (hQ.deep i)).symm)⟩
    refine ⟨a.zero, a.add, a.equiv, fun z' hz' g hg => (a.cocycle_eq st hz' hz g).trans ?_, a.cont⟩
    rw [hπ g hg, ← a.eq_sub hz' hz (st g z hz), c.unr g hg]
  · obtain ⟨x, hx, rfl⟩ := (P N).surjOn (a.anti (inertiaOff_anti Set.subset_union_left))
    exact ⟨x, ⟨hx, fun i => (dot_matVec ..).symm.trans ((congrArg _ (a.unr z hz _ (t i))).trans (map_zero _))⟩, rfl⟩

variable [Fintype ι] [DecidableEq ι]

theorem unique_num [IsLocalRing R] (hZ : IsStable K Z) (hW : W.IsRep A S) (hQ : IsNew K S Q)
    (hℓ : ∀ i, IsLineMat 1 (W (inK K (Q i).φ)) (ℓ i) 0 0) (M M' : GModel A W T Z (κ ⊕ ι)) :
    ∃ v : Rˣ, ∀ c, (∀ k, c k ∈ cycles W) → ∀ J, M.num Q ℓ c J = v * M'.num Q ℓ c J := by
  refine (unique hZ M M').imp fun v h c hc J => h _ (Sum.rec (fun k => closed_of_mem (hc k)) fun i => closed_single ?_)
  split_ifs
  · simpa using (hℓ i).vecMul_φ
  · rw [hW.unr _ (τ_mem_inertiaOff (hQ.deep i) (hQ.not_mem i)), vecMul_one]

theorem exists_comp [IsNoetherianRing A] (hZ : IsStable K Z) (hW : W.IsRep A S) (hQ : IsNew K S Q)
    (hℓ : ∀ i, IsLineMat 1 (W (inK K (Q i).φ)) (ℓ i) 0 0) (e : n ↪ ι) (M : GModel A W (S ∪ primes K Q) Z (κ ⊕ ι)) :
    ∃ M' : GModel A W (S ∪ primes K (Q ∘ e)) Z (κ ⊕ n), ∀ c J, M'.num (Q ∘ e) (ℓ ∘ e) c J = M.num Q ℓ c (J.map e) := by
  obtain ⟨o, _, g, hg⟩ : ∃ (o : Type) (_ : Fintype o) (g : n ⊕ o ≃ ι), ∀ i, e i = g (.inl i) :=
    ⟨_, inferInstance, (Equiv.sumCongr (.ofInjective e e.injective) (.refl _)).trans (.sumCompl (· ∈ Set.range e)), fun _ => rfl⟩
  have P := shrink (A := A) (W := W) (D := M.B) (u := M.u) (S := S ∪ primes K (Q ∘ e)) (Q := fun i => Q (g (.inr i))) (by
      convert M.presents using 2
      rw [Set.union_assoc]; congr 1
      ext; simp [hg, g.surjective.exists]) hZ M.mem (hW.mono Set.subset_union_left)
    ⟨fun _ => hQ.deep _, fun i a => by
      obtain ⟨j, t, ht, a⟩ := Set.mem_iUnion.1 (a.resolve_left (hQ.not_mem _))
      simpa [hg] using hQ.inj _ _ t ht a, fun i j t ht a => by simpa using hQ.inj _ _ t ht a⟩ fun _ => hℓ _
  let f : (Fin M.n ⊕ o) ⊕ κ ⊕ n ≃ Fin M.n ⊕ κ ⊕ ι := (Equiv.sumAssoc ..).trans (.sumCongr (.refl _)
    ((Equiv.sumComm ..).trans ((Equiv.sumAssoc ..).trans (.sumCongr (.refl _) g))))
  refine (exists_model P M.mem f).imp fun M' h c J => h _ _ ⟨?_, fun N _ _ x _ k => congrArg (dot · x) ?_⟩
  · rintro (i | i) <;> ext j <;> simp [f, hg]
  · rcases k with i | i <;> ext j <;> simp [f, hg, row]

end ArtinSoluble.L.Rep.PluckerModels
