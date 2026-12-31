import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms.Plucker
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms.LinesChart
noncomputable section
namespace ArtinSoluble.C.Gal.CyclotomicPoints
open Matrix Lines LineConditions Koszul₄ Density GenPos
variable {p : ℕ} [Fact p.Prime] {A R κ ι σ σ' V n k k' : Type} [CommRing A] [CA.IsCNL A] [CommRing R] [Algebra A R] [Field κ] [CharZero κ] [Algebra A κ]
  [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n] [Fintype k] [Fintype k']
  {K : LimitField p} {S T Z : Set (Place p)} {z : Place p} {Q : σ → Marked p} {Q' : σ' → Marked p} {H : Subgroup K.toSubgroup}
  {ρ : MatRep K.toSubgroup Unit R} {π : MatRep K.toSubgroup Unit κ} {v : V → Place p}

theorem exists_kill (hK : TotallyComplex K.toSubgroup) (hT : IsLevel K T) (hH : IsDeepCoset T H 1) (rep : π.IsRep A T) (s : SahLemmaHypotheses π.lin H) :
    ∃ (n : ℕ) (Q : Fin n → Marked p), Ok T H Q ∧ ∀ h ∈ π.cocycles A T, (∀ i, h (inK _ (Q i).φ) = 0) → h ∈ LinearMap.range (cobd π.lin) := by
  have := Selmer.finite_cocycles hK hT rep
  obtain ⟨n, Q, ok⟩ : ∃ (n : ℕ) (R : Fin n → Marked p), Ok T H R := ⟨0, ![], ⟨(·.elim0), (·.elim0), (·.elim0)⟩, (·.elim0)⟩
  obtain ⟨N, hN⟩ : ∃ N : Submodule κ (π.cocycles A T), ∀ h : π.cocycles A T, (∀ i, h.1 (inK _ (Q i).φ) = 0) → h ∈ N := ⟨⊤, fun _ _ => trivial⟩
  induction N using WellFoundedLT.induction generalizing n with | _ N ih
  by_contra no
  refine no ⟨n, Q, ok, fun h m z => by_contra fun ne => no ?_⟩
  obtain ⟨γ, hγ, g⟩ := s.exists_ne_zero (IsContCocycle.mul m) (mt Bundle.mem_range_iff.2 ne) proj_ne
  obtain ⟨Q', ok', e, new⟩ := ok.exists_succ A κ hH hT le_rfl hγ
  refine ih (N ⊓ LinearMap.ker (LinearMap.proj (inK _ (Q' (.last n)).φ) ∘ₗ (π.cocycles A T).subtype)) (inf_lt_left.2 fun le => g ?_) _ Q' ok'
    fun h z => ⟨hN h fun i => e i ▸ z _, z _⟩
  exact congrFun (((new T Set.subset_union_left).2 ⟨m, ne⟩).symm.trans (le (hN ⟨h, m⟩ z))) ()

theorem mem_of_dual {W C : Type} [AddCommGroup W] [Module κ W] [AddCommGroup C] [Module κ C] (_ : Module.Finite κ C) (Φ : W →ₗ[κ] C →ₗ[κ] κ) (L : Submodule κ W) {x}
    (h : ∀ b ∈ (L.map Φ).dualCoannihilator, Φ x b = 0) : Φ x ∈ L.map Φ := by
  rwa [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.map _ _), Submodule.mem_dualAnnihilator]

open Tate in
theorem exists_onto (hK : TotallyComplex K.toSubgroup) (hT : IsLevel K T) (hH : IsDeepCoset T H 1) (rep : π.IsRep A T) (s : SahLemmaHypotheses (π.tate A).lin H)
    (mem : ∀ i, v i ∈ T) (inj : ∀ i j, v j ∈ (v i).prime K → v j = v i) : ∃ (n : ℕ) (Q : Fin n → Marked p), Ok T H Q ∧
      ∀ x : ∀ w, π.localOneCocycles A w, ∃ h ∈ π.cocycles A (T ∪ primes K Q), (∀ i, (x (v i)).1 - Tate.loc (v i) h ∈ π.localOneCoboundaries (v i)) ∧
        ∀ Z ⊆ T, IsStable K Z → (∀ w ∈ Z, x w = 0) → h ∈ trivialOn π.lin Z := by
  classical
  obtain ⟨n, Q, ok, kill⟩ := exists_kill hK hT hH (rep.tate hT.2) s
  obtain ⟨m, u, hu, thr⟩ := exists_reps_through hT.1 mem inj
  have reps := reps_new hT.stable hu ok.1
  have lev := Bundle.level hT Q
  have rep' := rep.mono (Set.subset_union_left (t := primes K Q))
  have := Selmer.finite_cocycles hK lev (rep'.tate lev.2)
  refine ⟨n, Q, ok, fun x => ?_⟩
  suffices ∃ h ∈ π.cocycles A (T ∪ primes K Q), ∀ i, (x (u i)).1 - Tate.loc (u i) h ∈ π.localOneCoboundaries (u i) by
    obtain ⟨h, m, e⟩ := this
    refine ⟨h, m, fun i => (thr i).elim fun j k => k ▸ e j, fun Z le st z => (mem_trivialOn_iff (v := fun i : {i // u i ∈ Z} => u i) m
      ⟨(·.2), fun w m => ?_, fun i j g m e => Subtype.ext (hu.inj i j g m e)⟩).2 fun i => ?_⟩
    · obtain ⟨i, g, k, rfl⟩ := hu.surj w (le m)
      exact ⟨⟨i, by simpa using st _ (inv_mem k) _ m⟩, g, k, rfl⟩
    · have := e i
      rwa [z _ i.2, ZeroMemClass.coe_zero, zero_sub, neg_mem_iff] at this
  obtain ⟨y, hy, rfl, yq⟩ : ∃ y, (Sum.elim u fun w => (Q w).w) = y ∧ u = y ∘ .inl ∧ ∀ i, y (.inr i) = (Q i).w := ⟨_, rfl, rfl, fun _ => rfl⟩
  rw [hy] at reps
  let Φ := (pairAll rep' y).compl₂ (locAll (T ∪ primes K Q) A y (π.tate A))
  obtain ⟨x', z, e⟩ : Φ (fun i => x (y i)) ∈ (Submodule.pi (.range .inl) ⊥).map Φ := by
    refine mem_of_dual (W := ∀ i, π.localOneCocycles A (y i)) (C := (π.tate A).cocycles A (T ∪ primes K Q)) this Φ _ fun b hb => ?_
    have un : ∀ g ∈ inertiaOff K.toSubgroup T, ∀ x, (π.tate A).lin g x = x := fun g hg x => by simp [(rep.tate hT.2).unr g hg]
    have loc (i : Fin n) : b.1 (inK _ (Q i).τ) = 0 ∧ b.1 (inK _ (Q i).φ) = 0 := by
      have := (mem_ker_flip_pairAll (v := y) rep' (x := Sum.rec (fun _ => 0) fun i => locAll _ A y _ b (.inr i))).1 (LinearMap.ext fun x => by
        have := (Submodule.mem_dualCoannihilator b).1 hb _ ⟨Sum.rec (fun _ => 0) fun i => x (.inr i), by rintro _ ⟨i, rfl⟩; exact zero_mem _, rfl⟩
        simpa only [Φ, LinearMap.compl₂_apply, LinearMap.flip_apply, pairAll_apply, Fintype.sum_sum_type, map_zero, LinearMap.zero_apply] using this) (.inr i)
      obtain ⟨c, e⟩ : Tate.loc (Q i).w b.1 ∈ (π.tate A).localOneCoboundaries (Q i).w := yq i ▸ this
      have k {g} (m : g ∈ (Q i).w.D ⊓ K.toSubgroup) : b.1 (inK _ g) = (π.tate A).lin (inK _ g) c - c := toK_inK m ▸ (congrFun e _).symm
      rw [k (τ_loc (ok.1.deep i)), k (φ_loc (ok.1.deep i)), un _ (τ_mem_inertiaOff (ok.1.deep i) (ok.1.not_mem i))]
      simp [ok.line s i]
    obtain ⟨c, e⟩ := kill b.1 (Lines.lower b.2 un fun w hw n => (Set.mem_iUnion.1 (hw.resolve_left n)).elim fun i hi =>
      ⟨_, ok.1.deep i, ok.1.not_mem i, hi, (loc i).1⟩) fun i => (loc i).2
    exact LinearMap.congr_fun ((mem_ker_flip_pairAll (v := y) rep' (x := locAll _ A y _ b)).2 fun i => ⟨c, funext fun g => congrFun e (toK g)⟩) _
  obtain ⟨_, ⟨h, rfl⟩, b, hb, e⟩ := Submodule.mem_sup.1 ((poitouTate_aux hK lev reps rep').1.ge (LinearMap.sub_mem_ker_iff.2 e.symm))
  refine ⟨h, h.2, fun i => ?_⟩
  have := (mem_ker_pairAll rep').1 hb (.inl i)
  rwa [eq_sub_of_add_eq' e, Pi.sub_apply, Pi.sub_apply, show x' (.inl i) = 0 from z _ ⟨i, rfl⟩, sub_zero] at this

variable (Q ρ) in
abbrev kos (s f : Matrix σ k R) := diagonal (Koszul₄.X Q ρ) * f + diagonal (Koszul₄.Y Q ρ) * s

theorem mvec_submatrix {m N : Type} [AddCommGroup N] [Module R N] (e : k' ≃ k) (E : Matrix m k R) (x : k' → N) : mvec (E.submatrix id e) x = mvec E (x ∘ e.symm) :=
  funext fun i => by rw [eq_comm, mvec, ← e.sum_comp]; simp only [Function.comp_apply, e.symm_apply_apply]; rfl

theorem reindex {B : Matrix n k R} {s f u} (M : IsModel A T Z z Q ρ B s f u) (e : k' ≃ k) : ∃ (B : Matrix n k' R) (s f u : _), IsModel A T Z z Q ρ B s f u := by
  have : fromRows (B.submatrix id e) (kos Q ρ (s.submatrix id e) (f.submatrix id e)) = (fromRows B (kos Q ρ s f)).submatrix id e := by ext (i | i) j <;> simp
  refine ⟨B.submatrix id e, s.submatrix id e, f.submatrix id e, fun t => (u t).submatrix id e, this ▸ M.pres.reindex (.refl _) e, fun N _ _ _ _ x => ?_⟩
  rw [this]; simp only [mvec_submatrix]; exact M.co N _

theorem shrink {B : Matrix n k R} {s f u} (M : IsModel A (T ∪ primes K Q') Z z (Sum.elim Q Q') ρ B s f u) (hZ : IsStable K Z) (hz : z ∈ Z) (hρ : ρ.IsRep A T)
    (hQ : IsNew K T Q') : IsModel A T Z z Q ρ (fromRows B s.toRows₂) s.toRows₁ f.toRows₁ u := by
  have st := Lines.stable hZ
  have ker (N : Type) [AddCommGroup N] [Module R N] (x : k → N) : mvec (fromRows (fromRows B s.toRows₂) (kos Q ρ s.toRows₁ f.toRows₁)) x = 0 ↔
      mvec (fromRows B (kos (Sum.elim Q Q') ρ s f)) x = 0 ∧ ∀ i, mvec s x (.inr i) = 0 := by
    simp only [rows_eq_zero, mvec_diagonal_mul_add, Sum.forall]
    exact ⟨fun h => ⟨⟨h.1.1, h.2, fun i => by simp [Koszul₄.X, hρ.unr _ (τ_mem_inertiaOff (hQ.deep i) (hQ.not_mem i)), show mvec s x (.inr i) = 0 from h.1.2 i]⟩, h.1.2⟩,
      fun h => ⟨⟨h.1.1, h.2⟩, h.1.2.1⟩⟩
  refine ⟨fun N _ _ _ _ => ?_, fun N _ _ _ _ x h i => M.co N x ((ker N x).1 h).1 (.inl i)⟩
  simp only [ker]
  refine ⟨fun x hx => ?_, (M.pres N).injOn.mono fun _ a => a.1, fun b (a : IsSymbol ..) => ?_⟩
  · have a : IsSymbol A (ρ.tensor N) _ Z fun t => mvec (u t) x := (M.pres N).mapsTo hx.1
    have hπ : ∀ g ∈ inertiaOff K.toSubgroup T, ∀ x, ρ.tensor N g x = x := fun g hg x => by simp [hρ.unr g hg]
    have c := Lines.lower (a.cocycle st hz) hπ fun w hw hwS => (Set.mem_iUnion.1 (hw.resolve_left hwS)).elim fun i hi =>
      ⟨_, hQ.deep i, hQ.not_mem i, hi, funext fun _ => (M.co N x hx.1 (.inr i)).1.trans (hx.2 i)⟩
    refine ⟨a.zero, a.add, a.equiv, fun z' hz' g hg => (a.cocycle_eq st hz' hz g).trans ?_, a.cont⟩
    rw [hπ g hg, ← a.eq_sub hz' hz (st g z hz), c.unr g hg]
  · obtain ⟨x, hx, rfl⟩ := (M.pres N).surjOn (a.anti (inertiaOff_anti Set.subset_union_left))
    exact ⟨x, ⟨hx, fun i => (M.co N x hx (.inr i)).1.symm.trans (congrFun (a.unr z hz _ (τ_mem_inertiaOff (hQ.deep i) (hQ.not_mem i))) ())⟩, rfl⟩

variable (K z) in
def row (u : Place p × Place p → Matrix Unit k R) (g : 𝔾 p) : k → R := u (z, inK K.toSubgroup g • z) ()

theorem isGal {B : Matrix n (n ⊕ ι ⊕ σ) R} {s f u} (M : IsModel A T Z z Q ρ B s f u) (hZ : IsStable K Z) (hz : z ∈ Z) (hρ : ρ.IsRep A T) (hQ : IsNew K Z Q) :
    IsGal A ρ T (Z ∪ primes K Q) z fun g : ι → _ => (fromRows B (fromRows (.of fun i => row K z u (g i)) (kos Q ρ s f))).det := by
  obtain ⟨v, P, hv⟩ := M.strict hZ hz hρ hQ rfl
  let e : ((n ⊕ σ) ⊕ σ) ⊕ ι ≃ (n ⊕ ι ⊕ σ) ⊕ σ := .ofBijective (Sum.elim (Sum.map (Sum.map id .inr) id) fun i => .inl (.inr (.inl i)))
    (by simp [Function.Bijective, Function.Injective, Function.Surjective])
  refine ⟨_, inferInstance, inferInstance, _, _, P.reindex (.refl _) e, fun g => ?_⟩
  refine Eq.trans ?_ (ArtinFormalism.det_congr (U := (fromCols (.of fun i => row K z u (g i)) 0).submatrix id e) fun N _ _ x hx i => ?_)
  · refine ((det_submatrix_equiv_self e _).trans (Koszul₄.det_strict B (.of fun i => row K z u (g i)) s f (Koszul₄.X Q ρ) (Koszul₄.Y Q ρ))).symm.trans (congrArg det ?_)
    ext i j
    obtain ⟨j, rfl⟩ := e.symm.surjective j
    rcases i with ((i | i) | i) | i <;> simp only [submatrix_apply, fromRows_apply_inl, fromRows_apply_inr, e.apply_symm_apply] <;> cases j <;> rfl
  let _ := Module.compHom N (algebraMap A R)
  have : IsScalarTower A R N := .of_algebraMap_smul fun _ _ => rfl
  refine Eq.trans ?_ (congrFun (mvec_submatrix e (v (z, inK K.toSubgroup (g i) • z)) x).symm ())
  rw [(hv N (x ∘ e.symm) ((mvec_submatrix ..).symm.trans hx)).2 (z, inK K.toSubgroup (g i) • z) ⟨hz, hZ _ (inK K.toSubgroup (g i)).2 _ hz⟩, mvec_submatrix]; simp [mvec, row]

variable [CA.IsCNL R] [IsLocalHom (algebraMap A R)] (y : R →ₐ[A] κ)

theorem at_point {B : Matrix n k R} {s f u} (M : IsModel R T Z z Q ρ B s f u) (hT : IsLevel K T) (hZ : IsStable K Z) (e : π = ρ.map y.toRingHom) (rep : π.IsRep A T)
    (line : ∀ i j, y (kos Q ρ s f i j) = 0) : Set.BijOn (fun x t => (u t).map y *ᵥ x) {x | B.map y *ᵥ x = 0} (π.H1 A T Z κ) ∧
      ∀ x, B.map y *ᵥ x = 0 → ∀ i, y ∘ row K z u (Q i).τ ⬝ᵥ x = y ∘ s i ⬝ᵥ x ∧ y ∘ row K z u (Q i).φ ⬝ᵥ x = y ∘ f i ⬝ᵥ x := by
  let _ := y.toRingHom.toAlgebra
  have : IsScalarTower A R κ := .of_algHom y
  have ker (x : k → κ) : mvec (fromRows B (kos Q ρ s f)) x = 0 ↔ B.map y *ᵥ x = 0 :=
    (rows_eq_zero ..).trans (and_iff_left fun i => Finset.sum_eq_zero fun j _ => mul_eq_zero_of_left (line i j) _)
  refine ⟨?_, fun x h => M.co κ x ((ker x).2 h)⟩
  rw [← show (π.H1 R T Z κ : Set (Place p × Place p → Unit → κ)) = π.H1 A T Z κ from Set.ext fun _ => rep.isSymbol_extend R hT.1 hZ, e]
  simp only [← ker]; exact M.pres.base_symbol κ κ

variable (ρ) in
def IsRel (r : 𝔾 p →₀ R) : Prop := ∀ (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] J (h : K.toSubgroup → Unit → M),
  IsContCocycle R (ρ.tensor M) J h → Finsupp.linearCombination R (fun g => h (inK _ g) ()) r = 0

theorem IsRel.mem {r} (h : IsRel ρ r) {D : Matrix n k R} {u} (P : Presents (ρ.H1 R T Z) D u) (hZ : IsStable K Z) (hz : z ∈ Z) :
    ∃ a, a ᵥ* D = Finsupp.linearCombination R (row K z u) r := by
  classical
  let N := LinearMap.range D.vecMulLinear
  have e {m : Type} (E : Matrix m k R) (i) : mvec E (fun j => N.mkQ (Pi.single j 1)) i = N.mkQ (E i) := by
    simp only [mvec, ← map_smul, ← map_sum, ← pi_eq_sum_univ']
  have a : IsSymbol R (ρ.tensor (_ ⧸ N)) _ Z fun t => mvec (u t) fun j => N.mkQ (Pi.single j 1) := (P (_ ⧸ N)).mapsTo (funext fun i => (e D i).trans
    ((Submodule.Quotient.mk_eq_zero _).2 ⟨Pi.single i 1, by simp; rfl⟩))
  have := h _ _ _ (a.cocycle (Lines.stable hZ) hz)
  simp only [e] at this
  exact (Submodule.Quotient.mk_eq_zero N).1 ((Finsupp.apply_linearCombination R N.mkQ _ r).trans this)

theorem exists_split (hZ : Defect K S Z z (Fintype.card ι)) (hρ : ρ.IsRep R (S ∪ primes K Q)) (hQ : IsNew K S Q) (e : π = ρ.map y.toRingHom) (rep : π.IsRep A S)
    (line : ∀ i, π (inK _ (Q i).φ) = 1) (hH : IsDeepCoset (S ∪ primes K Q) H 1) (s1 : SahLemmaHypotheses π.lin H) (s2 : SahLemmaHypotheses (π.tate A).lin H)
    (d : R →+ κ) (der : ∀ a b, d (a * b) = y a * d b + d a * y b) (cyc : ∀ q : Marked p, q.IsDeep K → d (ρ (inK _ q.τ) () ()) = 0 ∧ d (ρ (inK _ q.φ) () ()) = 0)
    (mem : ∀ i, v i ∈ S \ Z) (inj : ∀ i j, v j ∈ (v i).prime K → j = i) (r : V → 𝔾 p →₀ R) (rel : ∀ i, IsRel ρ (r i)) (loc : ∀ i, IsCycle ρ (v i).D (r i))
    (r0 : ∀ i g, y (r i g) = 0) (r1 : ∀ i, ∃ x ∈ π.localOneCocycles A (v i), evalChainOnCocycle ((r i).mapRange d d.map_zero) x = 1) :
    ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n) (B : Matrix n (n ⊕ ι ⊕ σ) R) (s f u : _) (a : Matrix V n R) (b : Matrix V σ R) (E : Matrix n V κ),
      IsModel R (S ∪ primes K Q) Z z Q ρ B s f u ∧ (.of fun i => Finsupp.linearCombination R (row K z u) (r i)) = a * B + b * kos Q ρ s f ∧ a.map y * E = 1 := by
  classical
  have lev := Bundle.level hZ.level Q
  have rep' := rep.mono (Set.subset_union_left (t := primes K Q))
  obtain ⟨m, Q', ok, onto⟩ := exists_onto hZ.complex lev hH rep' s2 (fun i => .inl (mem i).1) fun i j h => congrArg v (inj i j h)
  have pr : S ∪ primes K (Sum.elim Q Q') = S ∪ primes K Q ∪ primes K Q' := by rw [Set.union_assoc]; exact congrArg _ Set.iUnion_sum
  have new : IsNew K S (Sum.elim Q Q') := ⟨Sum.rec hQ.deep ok.1.deep, Sum.rec hQ.not_mem fun i h => ok.1.not_mem i (.inl h), by
    rintro (i | i) (j | j) g m e
    · exact congrArg _ (hQ.inj i j g m e)
    · exact (ok.1.not_mem j (.inr (Set.mem_iUnion.2 ⟨i, g, m, e⟩))).elim
    · exact (ok.1.not_mem i (.inr (Set.mem_iUnion.2 ⟨j, g⁻¹, inv_mem m, inv_smul_eq_iff.2 e.symm⟩))).elim
    · exact congrArg _ (ok.1.inj i j g m e)⟩
  obtain ⟨n, _, _, _, _, _, _, M⟩ := exists_model hZ (hρ.mono (pr ▸ Set.subset_union_left)) new
  obtain ⟨B, s, f, u, M⟩ := reindex (k' := (n ⊕ Fin m) ⊕ ι ⊕ σ) M (Fintype.equivOfCardEq (by simp; omega))
  rw [pr] at M
  have d1 : d 1 = 0 := by simpa using der 1 1
  have ρy (g) : y (ρ g () ()) = π g () () := e ▸ rfl
  have k0 (i j) : y (kos (Sum.elim Q Q') ρ s f i j) = 0 ∧ d (kos (Sum.elim Q Q') ρ s f i j) = 0 := by
    simp [der, d1, ρy, cyc _ (new.deep i), rep.unr _ (τ_mem_inertiaOff (new.deep i) (new.not_mem i)),
      show π (inK _ (Sum.elim Q Q' i).φ) = 1 from i.rec line (ok.line s1)]
  have dv (i) (h : 𝔾 p → R) : d (val (r i) h) = val ((r i).mapRange d d.map_zero) (y ∘ h) := by
    simp [val, Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index, map_finsuppSum, der]; simp [Finsupp.sum, r0]
  have loc' (i) : IsCycle π (v i).D ((r i).mapRange d d.map_zero) := ⟨fun g m => (loc i).mem g (Finsupp.support_mapRange m),
    .trans (congrArg (val _) (funext fun g => by simp [cobd, mvec, mulVec, ρy])) ((dv i _).symm.trans ((congrArg d (loc i).zero).trans d.map_zero))⟩
  choose a ha using fun i => (rel i).mem M.pres hZ.stable hZ.mem
  have dual (j : V) : ∃ E : n → κ, ∀ i, ∑ l, y (a i (.inl l)) * E l = (1 : Matrix V V κ) i j := by
    obtain ⟨c, hc, c1⟩ := r1 j
    obtain ⟨h, hh, eq, tr⟩ := onto (Pi.single (v j) ⟨c, hc⟩)
    have rep'' := rep'.mono (Set.subset_union_left (t := primes K Q'))
    obtain ⟨b, hb, w, eb⟩ := exists_symbol ⟨hZ.stable, hZ.level.finite.subset (Set.image_mono hZ.subset)⟩ hZ.mem rep''
      ⟨hh, tr Z (hZ.subset.trans Set.subset_union_left) hZ.stable fun w m => Pi.single_eq_of_ne (ne_of_mem_of_not_mem m (mem j).2) _⟩
    obtain ⟨x, hx, rfl⟩ := (at_point y M (Bundle.level lev Q') hZ.stable e rep'' fun i j => (k0 i j).1).1.surjOn hb
    refine ⟨B.map d *ᵥ x, fun i => ?_⟩
    have : Finsupp.linearCombination κ (fun g => (u (z, inK K.toSubgroup g • z)).map y ()) ((r i).mapRange d d.map_zero) =
        (y ∘ a i ∘ .inl) ᵥ* B.map d + (d ∘ a i ∘ .inl) ᵥ* B.map y := funext fun l => by
      refine ((Finsupp.apply_linearCombination κ (LinearMap.proj l) _ _).trans (dv i (row K z u · l)).symm).trans ?_
      rw [show val (r i) (row K z u · l) = _ from ((congrFun (ha i) l).trans (Finsupp.apply_linearCombination R (LinearMap.proj l) _ _)).symm]
      generalize hk : kos (Sum.elim Q Q') ρ s f = D at k0
      rw [← kos, hk]; simp [vecMul, dotProduct, der, k0, Finset.sum_add_distrib]
    replace := congrArg (· ⬝ᵥ x) this
    simp only [add_dotProduct, ← dotProduct_mulVec, hx.out, dotProduct_zero, add_zero] at this
    refine this.symm.trans ((row_dot (fun t => (u t).map y) _ x).trans ((congrArg (val _) (funext fun g => congrFun (eb _) ())).trans
      (((loc' i).evalChainOnCocycle_sub h w).trans ?_)))
    obtain ⟨w, k⟩ := eq i
    rw [← (loc' i).evalChainOnCocycle_sub h (-w), map_neg, sub_neg_eq_add]
    refine (frm_loc (loc' i) _).symm.trans ((congrArg (frm _ _) (add_eq_of_eq_sub' k)).trans ?_)
    obtain rfl | ne := eq_or_ne i j
    · rw [Pi.single_eq_same, one_apply_eq]; exact c1
    · rw [Pi.single_eq_of_ne fun h => ne (inj j i ⟨1, one_mem _, by simp [h]⟩), one_apply_ne ne]; exact map_zero _
  choose E hE using dual
  refine ⟨_, inferInstance, inferInstance, _, _, _, u, .of fun i => Sum.elim (a i ∘ .inl) fun l => a i (.inr (.inr l)) * Koszul₄.Y Q' ρ l,
    .of fun i l => a i (.inr (.inl l)), fromRows (of E)ᵀ 0, shrink M hZ.stable hZ.mem hρ ok.1, ?_, by ext; simp [mul_apply, hE]⟩
  ext i j
  rw [of_apply, ← ha, Matrix.add_apply, mul_apply, mul_apply]
  simp [vecMul, dotProduct, Koszul₄.X, Koszul₄.Y, hρ.unr _ (τ_mem_inertiaOff (ok.1.deep _) (ok.1.not_mem _)), mul_assoc]; abel

end ArtinSoluble.C.Gal.CyclotomicPoints
