import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.PadicKroneckerClass.CechChains
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele
noncomputable section
open Matrix NumberField IsDedekindDomain Filter Topology Set
namespace ArtinSoluble.Z.K.PadicKroneckerClass
set_option linter.unusedSectionVars false
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n n' n'' I I' : Type} [Fintype n] [Fintype n']
  [Fintype n''] {S : Smoothing k n} {U : I → Set (n → Af k)} {T T' Z : Set (n → Af k)} {F F' : (n → Af k) → ℂ_[p]}
  {R : Subring ℂ_[p]} {r : ℕ}
variable {A : Matrix n n' k} {K : Type} [CommRing K] [Algebra k K] {U' : I' → Set (n' → Af k)}

variable (A) in
def mp : (n' → K) →+ n → K := (A.map (algebraMap k K)).mulVecLin.toAddMonoidHom
variable (A) in
def pm : (n → K) →+ n' → K := .mk' (· ᵥ* A.map (algebraMap k K)) (add_vecMul _)

theorem mp_mul (B : Matrix n' n'' k) (x : n'' → K) : mp (A * B) x = mp A (mp B x) := by simp [mp]
theorem rightMatrixAction_mul (B : Matrix n' n'' k) (x : n → K) : pm (A * B) x = pm B (pm A x) := by simp [pm]
@[simp] theorem mp_one [DecidableEq n] (x : n → K) : mp (1 : Matrix n n k) x = x := by simp [mp]
@[simp] theorem pm_one [DecidableEq n] (x : n → K) : pm (1 : Matrix n n k) x = x := by simp [pm]
theorem dot_mp (y : n → K) (x) : y ⬝ᵥ mp A x = pm A y ⬝ᵥ x := dotProduct_mulVec _ _ _

def at' (w : Pl k) : Af k →+* w.adicCompletion k := RestrictedProduct.evalRingHom _ w
theorem mp_at (x : n' → Af k) (w i) : mp A x i w = mp A (x · w) i := map_sum (at' w) _ _
theorem pm_apply_place (x : n → Af k) (w i) : pm A x i w = pm A (x · w) i := map_sum (at' w) _ _

theorem mp_zeroAt {P} {x : n' → Af k} (h : x ∈ zeroAt P) : mp A x ∈ zeroAt P := fun i w m => by
  rw [mp_at, show (x · w) = 0 from funext (h · w m), map_zero]; rfl

variable (S A) in
abbrev comap : Smoothing k n' := ⟨S.w, pm A '' S.Y, S.Λ.comap ((A.map (algebraMap k _)).mulVecLin.restrictScalars _)⟩

theorem comap_mul (B : Matrix n' n'' k) : comap S (A * B) = comap (comap S A) B := by
  refine congrArg₂ (Smoothing.mk S.w) (by simp only [image_image, rightMatrixAction_mul]) ?_
  ext; simp

theorem isCompact_trans (h : S.Good X) : ∃ C, IsCompact C ∧ S.trans ⊆ C := by
  classical
  have le : cofinite ≤ 𝓟 {S.w}ᶜ := by simp
  let f (a : S.w.adicCompletion k) : Af k := RestrictedProduct.inclusion _ _ le
    ⟨Pi.single S.w a, fun w (h : w ≠ S.w) => by simp [h]⟩
  have c : Continuous f := (RestrictedProduct.continuous_inclusion le).comp (RestrictedProduct.continuous_rng_of_principal.2 (continuous_single S.w))
  refine ⟨_, h.Λ_compact.image (Continuous.piMap fun _ => c), fun t m => ⟨_, m.2, funext fun i => FiniteAdeleRing.ext _ fun w => ?_⟩⟩
  change Pi.single (M := fun w : Pl k => w.adicCompletion k) S.w (t i S.w) w = _
  obtain rfl | ne := eq_or_ne w S.w
  exacts [by simp, by simp [ne, m.1 i w ne]]

theorem exists_lattice (h : S.Good X) : ∃ L : AddSubgroup (n → Af k), IsCompact (L : Set (n → Af k)) ∧ IsOpen (L : Set (n → Af k)) ∧
    S.trans ⊆ L ∧ ∀ x ∈ L, (x · S.w) ∈ S.Λ := by
  obtain ⟨C, c, le⟩ := isCompact_trans h
  obtain ⟨m, ne, hm⟩ := exists_subset_box c
  obtain ⟨M, hM⟩ : ∃ M : AddSubgroup (n → Af k), M = (fun x : n → Af k => (x · S.w)) ⁻¹' S.Λ :=
    ⟨S.Λ.toAddSubgroup.comap ((at' S.w).toAddMonoidHom.compLeft n), rfl⟩
  have co : Continuous fun x : Af k => x S.w := RestrictedProduct.continuous_eval S.w
  have o : IsOpen (M : Set (n → Af k)) := by rw [hM]; exact h.Λ_open.preimage (continuous_pi fun i => co.comp (continuous_apply i))
  have mem : ∀ x : n → Af k, x ∈ box univ 0 (m : k)⁻¹ ↔ ∀ i, ∀ w ∈ univ, Valued.v (at' w (x i) - 0) ≤ w.valuation k (m : k)⁻¹ := fun _ => .rfl
  obtain ⟨N, hN⟩ : ∃ N : AddSubgroup (n → Af k), N = box univ (0 : n → Af k) (m : k)⁻¹ := by
    refine ⟨.ofSub (box univ 0 (m : k)⁻¹) ⟨0, by simp [mem]⟩ ?_, rfl⟩
    simp only [mem, sub_zero, ← sub_eq_add_neg, Pi.sub_apply, map_sub]
    exact fun x a y b i w k => Valuation.map_sub_le _ (a i w k) (b i w k)
  use N ⊓ M
  rw [AddSubgroup.coe_inf, hN]
  exact ⟨(isCompact_box _ _).inter_right (M.isClosed_of_isOpen o), (isClopen_box _ _ (by simpa)).2.inter o,
    fun t k => ⟨hm (le k), hM.ge k.2⟩, fun _ k => hM.le k.2⟩

theorem exists_perp' [DecidableEq n'] {L : AddSubgroup (n → Af k)} (cL : IsCompact (L : Set (n → Af k))) (oL : IsOpen (L : Set (n → Af k)))
    {B : Matrix n' n k} (e : B * A = 1) (u : n' → Af k) (hu : ∀ t, mp A t ∈ L → psi k (t ⬝ᵥ u) = 1) :
    ∃ v, (∀ t ∈ L, psi k (v ⬝ᵥ t) = 1) ∧ pm A v = u := by
  obtain ⟨cP, oP, bi⟩ := perp L cL oL
  obtain ⟨P, hP⟩ : ∃ P : AddSubgroup (n → Af k), P = {u | ∀ t ∈ L, psi k (u ⬝ᵥ t) = 1} :=
    ⟨.ofSub {u | ∀ t ∈ L, psi k (u ⬝ᵥ t) = 1} ⟨0, by simp⟩ fun x a y b t m => by
      simp [AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, a t m, b t m], rfl⟩
  rw [← hP] at cP oP
  have cA : Continuous (pm (K := Af k) A) := continuous_id.matrix_vecMul continuous_const
  have cB : Continuous (pm (K := Af k) B) := continuous_id.matrix_vecMul continuous_const
  have le : P.comap (pm B) ≤ P.map (pm A) := fun x m => ⟨_, m, by rw [← rightMatrixAction_mul, e, pm_one]⟩
  obtain ⟨v, hv, eq⟩ := (perp (P.map (pm A)) (cP.image cA) (AddSubgroup.isOpen_mono le (oP.preimage cB))).2.2 u fun x hx =>
    hu x (bi _ fun v m => by rw [dot_mp, dotProduct_comm]; exact hx _ ⟨v, hP.ge m, rfl⟩)
  exact ⟨v, hP.le hv, eq⟩

open Classical in
theorem idem_at (P : Set (Pl k)) (x : n → Af k) (i w) : (idem P • x) i w = (if w ∈ P then 1 else 0) * x i w := rfl

theorem exists_perp [DecidableEq n'] (h : S.Good X) {B : Matrix n' n k} (e : B * A = 1) (u : n' → Af k)
    (hu : ∀ t ∈ (comap S A).trans, psi k (u ⬝ᵥ t) = 1) : ∃ v : n → Af k, (∀ t ∈ S.trans, psi k (v ⬝ᵥ t) = 1) ∧ pm A (v · S.w) = (u · S.w) := by
  obtain ⟨L, cL, oL, le, ge⟩ := exists_lattice h
  obtain ⟨v, hv, eq⟩ := exists_perp' cL oL e (idem {S.w} • u) fun x hx => by
    rw [dotProduct_comm, smul_dotProduct, ← dotProduct_smul]
    refine hu _ ⟨fun i w m => by rw [idem_at, if_neg m, zero_mul], ?_⟩
    have := ge _ hx
    simp only [mp_at, idem_at, mem_singleton, if_true, one_mul] at this ⊢
    exact this
  exact ⟨v, fun t m => hv t (le m), funext fun i => by rw [← pm_apply_place, eq, idem_at]; simp⟩

theorem good_comap [DecidableEq n'] (h : S.Good X) {B : Matrix n' n k} (e : B * A = 1) (ne : ∀ y ∈ S.Y, pm A y ≠ 0) : (comap S A).Good X where
  mult := h.mult
  Λ_compact := (h.Λ_compact.image (f := mp B) (continuous_const.matrix_mulVec continuous_id)).of_isClosed_subset
    (h.Λ_compact.isClosed.preimage (continuous_const.matrix_mulVec continuous_id)) fun x m => ⟨mp A x, m, by rw [← mp_mul, e, mp_one]⟩
  Λ_open := h.Λ_open.preimage (continuous_const.matrix_mulVec continuous_id)
  Y_compact := h.Y_compact.image (continuous_id.matrix_vecMul continuous_const)
  Y_zero := fun ⟨y, m, e⟩ => ne y m e
  Y_add := by
    rintro _ ⟨y, m, rfl⟩ u hu
    obtain ⟨v, hv, eq⟩ := exists_perp h e u hu
    exact ⟨_, h.Y_add y m v hv, by rw [map_add, eq]⟩

theorem mp_trans {t} (h : t ∈ (comap S A).trans) : mp A t ∈ S.trans := ⟨mp_zeroAt h.1, by simp only [mp_at]; exact h.2⟩

theorem ST.comap (h : ST X S T) (hA : Function.Injective A.mulVec) : ST X (comap S A) (mp A ⁻¹' T) :=
  ⟨(h.1.comap A hA).1, fun x m t u => by rw [mem_preimage, map_add]; exact h.2 _ m _ (mp_trans u)⟩

section
variable {T' : Set (n' → Af k)} (hA : Function.Injective A.mulVec) (t : X.IsTube T) (le : ∀ x ∈ T', mp A x ∈ T)
include le
theorem FunctionsZeroModulo.comap {a} (h : F ∈ FunctionsZeroModulo X T a) : F ∘ mp A ∈ FunctionsZeroModulo X T' a := fun x m => h _ ⟨le x m.1, mp_zeroAt m.2⟩
include hA t
theorem O.comap (h : F ∈ O X T R) : F ∘ mp A ∈ O X T' R := O.of (sec_anti ((t.comap A hA).2 R F (O.sec h t)) le)
theorem SheafSections₂.comap (h : F ∈ SheafSections₂ X S T R) : F ∘ mp A ∈ SheafSections₂ X (comap S A) T' R := ⟨O.comap hA t le h.1, fun ν kill x m => by
  classical
  refine Eq.trans ?_ (h.2 (ν.mapDomain (mp A)) ⟨fun t m => ?_, fun y m => ?_⟩ _ ⟨le x m.1, mp_zeroAt m.2⟩)
  · simp only [Function.comp, map_sub]
    exact (Finsupp.sum_mapDomain_index (h := fun t a => X.ι a * F (mp A x - t)) (by simp) (by simp [add_mul])).symm
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support m); exact mp_trans (kill.1 t ht)
  · refine (Finsupp.sum_mapDomain_index (h := fun t a => a * psi k (y ⬝ᵥ t)) (by simp) (by simp [add_mul])).trans ?_
    simp only [dot_mp]; exact kill.2 _ ⟨_, m, by simp only [pm_apply_place]⟩⟩
end

variable (A) in
def cechChainPushforward (f : I' → I) : Ch k p n' I' →+ Ch k p n I :=
  .mk' (· ∘ₗ (LinearMap.funLeft _ _ (mp A)).compLeft _ ∘ₗ .funLeft _ _ (List.map f)) fun _ _ => rfl
@[simp] theorem cechChainPushforward_apply (f : I' → I) (φ : Ch k p n' I') (c) : cechChainPushforward A f φ c = φ fun s x => c (s.map f) (mp A x) := rfl

variable (X S U) in
def Cx : ℕ → AddSubgroup (Ch k p n I)
  | 0 => Null X S U
  | r + 1 => Chain X U (r + 1)

theorem complex_eq_chain_of_ne_zero (h : r ≠ 0) : Cx X S U r = Chain X U r := by cases r; exacts [(h rfl).elim, rfl]

theorem Cov.exact' (C : Cov X S U Z) (low : Z = ∅ ∨ r < dim k n) (hr : r ≠ 0) : Exact bd (Cx X S U) (Cx X S U 0) r := by
  rw [Exact, complex_eq_chain_of_ne_zero hr]; exact C.exact low hr

theorem cechChainPushforward_mem (hA : Function.Injective A.mulVec) (hU : ∀ i, ST X S (U i)) (f : I' → I) (le : ∀ i, ∀ x ∈ U' i, mp A x ∈ U (f i)) {φ}
    (h : φ ∈ Cx X (comap S A) U' r) : cechChainPushforward A f φ ∈ Cx X S U r := by
  replace le : ∀ s, ∀ x ∈ meet U' s, mp A x ∈ meet U (s.map f) := fun s x h => List.forall_mem_map.2 fun i m => le i x (h i m)
  obtain _ | r := r
  · refine fun c c₀ m => (cechChainPushforward_apply f φ c).trans (h _ (by simp [c₀, Pi.zero_def]) fun s => ?_)
    obtain rfl | ne := eq_or_ne s []
    · simp [c₀, ← Pi.zero_def]
    · exact SheafSections₂.comap hA (st_meet hU (by simpa)).1 (le s) (m _)
  refine (AddSubgroup.closure_le (.comap (cechChainPushforward A f) (Chain X U (r + 1)))).2 ?_ h
  rintro φ ⟨s, m, l, hm, e⟩
  have t := (st_meet hU (s := s.map f) (by simp [l])).1
  exact AddSubgroup.subset_closure ⟨s.map f, m ∘ₗ .funLeft _ _ (mp A), by simpa, ⟨fun F u a v =>
    hm.bound _ (O.comap hA t (le s) u) a (FunctionsZeroModulo.comap (le s) v), fun F u => hm.witt _ (O.comap hA t (le s) u)⟩, fun _ => e _⟩

def ev (s : List I) : Ch k p n I := LinearMap.proj (φ := fun _ => ℂ_[p]) 0 ∘ₗ .proj s
@[simp] theorem ev_apply (s) (c : List I → Fn k p n) : ev s c = c s 0 := rfl

theorem ev_mem (hU : ∀ i, ST X S (U i)) (h : ∀ i, 0 ∈ U i) (s : List I) : ev s ∈ Cx X S U s.length := by
  obtain _ | ⟨i, s⟩ := s
  · exact fun c h _ => by simp [h]
  exact AddSubgroup.subset_closure ⟨i :: s, .proj 0, rfl, ⟨fun F _ a m => m 0 ⟨fun i _ => h i, fun _ _ _ => rfl⟩,
    fun F m => (O.sec m (st_meet hU (by simp)).1).2 0 ⟨fun i _ => h i, fun _ _ _ => rfl⟩⟩, fun _ => rfl⟩

theorem coboundary_cechChain_apply {V : Type} (h : List V → Ch k p n I) (s c) : cob h s c = cob (h · c) s := map_cob (LinearMap.evalAddMonoidHom c) h s

variable [DecidableEq n]

theorem exists_matrix (E : Submodule k (n → k)) : ∃ (m : ℕ) (A : Matrix n (Fin m) k) (B : Matrix (Fin m) n k),
    B * A = 1 ∧ (∀ y, A *ᵥ y ∈ E) ∧ ∀ x ∈ E, A *ᵥ B *ᵥ x = x := by
  have e := (Module.finBasis k E).equivFun
  obtain ⟨g, hg⟩ := e.toLinearMap.exists_extend
  replace hg : ∀ x : E, g x = e x := LinearMap.congr_fun hg
  exact ⟨_, (E.subtype ∘ₗ e.symm.toLinearMap).toMatrix', g.toMatrix', ext_iff_mulVec.2 fun x => by rw [← mulVec_mulVec]; simp [hg, -mulVec_mulVec],
    by simp, fun x h => by simp [hg ⟨x, h⟩, -mulVec_mulVec]⟩

variable (X S U Z) in
structure IsEquivariantTubeCover (G : Config k n) [MulAction G.Γ I] : Prop extends Cov X S U Z where
  dis : ∀ i, Disjoint (U i) Z
  zero : ∀ i, 0 ∈ U i
  smul : ∀ γ i, ∀ x ∈ U i, mp (G.ρ γ).val x ∈ U (γ • i)
  comap : ∀ γ, comap S (G.ρ γ).val = S

theorem inj_gl (g : GL n k) : Function.Injective g.val.mulVec := mulVec_injective_of_isUnit g.isUnit

theorem cov_bdry {G : Config k n} {Λ} (C : Cov X ⟨G.w₂, G.Y, Λ⟩ U Z) (sub : ∀ x ∈ Z, (x · G.w₁) ∈ G.Z) {v t} (bd : G.Bdry (v :: t))
    [DecidableEq n'] {B : Matrix n' n k} (e : B * A = 1) (mem : ∀ y, A *ᵥ y ∈ G.E v) (fix : ∀ x, (∀ u ∈ v :: t, x ∈ G.E u) → A *ᵥ B *ᵥ x = x) :
    Cov X (comap ⟨G.w₂, G.Y, Λ⟩ A) (mp A ⁻¹' U ·) ∅ := by
  refine ⟨good_comap C.good e fun y hy z => ?_, isFin_empty, nofun, fun i => (C.tube i).comap fun x y h => by simpa [e] using congr(B *ᵥ $h),
    C.cover.imp fun s h x _ => by
      refine mem_iUnion₂.2 (mem_iUnion₂.1 (@h (mp A x) fun m => ?_) :)
      obtain ⟨y, hy, ne⟩ := G.E_miss v _ (sub _ m)
      have : y ᵥ* A = 0 := dotProduct_eq_zero _ fun u => by rw [← dotProduct_mulVec, hy _ (mem u)]
      replace : pm A (fun i => algebraMap k (G.w₁.adicCompletion k) (y i)) = 0 := funext fun j =>
        (RingHom.map_vecMul _ A y j).symm.trans (by rw [this]; exact map_zero _)
      simp only [mp_at, dot_mp, this, zero_dotProduct] at ne
      exact ne rfl⟩
  obtain ⟨a, ha, ne⟩ := bd y hy
  rw [← fix a ha] at ne
  simp only [RingHom.map_mulVec] at ne
  exact ne ((dot_mp (A := A) y _).trans (by rw [z, zero_dotProduct]))

theorem IsEquivariantTubeCover.exists_cycle {G : Config k n} [MulAction G.Γ I] (C : IsEquivariantTubeCover X S U Z G) {Λ} (eS : S = ⟨G.w₂, G.Y, Λ⟩) (sub : ∀ x ∈ Z, (x · G.w₁) ∈ G.Z)
    (g : G.V → I) (hg : ∀ (γ : G.Γ) v, g (γ • v) = γ • g v) : ∃ h : List G.V → Ch k p n I,
    Eqv (fun γ : G.Γ => cechChainPushforward (G.ρ γ).val (γ • ·)) h ∧ h [] = 0 ∧ ∀ s : List G.V, s.length = dim k n →
      ev (s.map g) - cob h s ∈ Cx X S U (dim k n) ∧ bd (ev (s.map g) - cob h s) ∈ Cx X S U 0 ∧
      (G.Bdry s → ∃ b ∈ Cx X S U (dim k n + 1), ev (s.map g) - cob h s - bd b ∈ Cx X S U 0) := by
  have map : IsMap (A := Ch k p n I) (fun γ : G.Γ => cechChainPushforward (G.ρ γ).val (γ • ·)) bd fun s : List G.V => ev (s.map g) :=
    ⟨G.free, fun _ _ _ => LinearMap.ext fun _ => by simp [mp_mul, mul_smul, Function.comp_def],
      fun _ φ => LinearMap.ext fun _ => by simp only [bd_apply, cechChainPushforward_apply]; exact congrArg φ (funext₂ fun _ _ => by simp only [cob_apply, cob_map]),
      fun _ _ => LinearMap.ext fun _ => by simp [Function.comp_def, hg], fun _ => LinearMap.ext fun _ => by simp [coboundary_cechChain_apply, cob_map, cob_apply]⟩
  have down : ∀ s t, t ⊆ s → G.Bdry s → G.Bdry t := fun s t le h y m => (h y m).imp fun _ h => ⟨fun v m => h.1 v (le m), h.2⟩
  have inv : ∀ (γ : G.Γ) s, G.Bdry s → G.Bdry (s.map (γ • ·)) := fun γ s h y m => by
    obtain ⟨a, ha, ne⟩ := h _ (G.Y_smul γ y m)
    exact ⟨_, List.forall_mem_map.2 fun v m => G.E_smul γ v a (ha v m), by simp only [RingHom.map_mulVec, dotProduct_mulVec]; exact ne⟩
  replace inv : ∀ (γ : G.Γ) s, G.Bdry (s.map (γ • ·)) → G.Bdry s := fun γ s h => by simpa [Function.comp_def] using inv γ⁻¹ _ h
  choose m A B e mem fix using fun t : List G.V => exists_matrix (⨅ v ∈ t, G.E v)
  simp only [Submodule.mem_iInf] at mem fix
  have inj (t) : Function.Injective (A t).mulVec := fun x y h => by simpa [e] using congr(B t *ᵥ $h)
  have st (t i) := (C.tube i).comap (inj t)
  obtain ⟨M, hM⟩ : ∃ M : List G.V → ℕ → AddSubgroup (Ch k p n I), ∀ {t r a},
      a ∈ M t r ↔ ∃ φ ∈ Cx X (PadicKroneckerClass.comap S (A t)) (mp (A t) ⁻¹' U ·) r, cechChainPushforward (A t) id φ = a := ⟨fun _ _ => .map _ _, AddSubgroup.mem_map⟩
  have func : ∀ (γ : G.Γ) (s t : List G.V), t ⊆ s.map (γ • ·) → ∀ r, ∀ a ∈ M s r, cechChainPushforward (G.ρ γ).val (γ • ·) a ∈ M t r := fun γ s t le r a h => by
    obtain ⟨φ, h, rfl⟩ := hM.1 h
    obtain ⟨D, hD⟩ : ∃ D : Matrix (Fin (m t)) (Fin (m s)) k, A t * D = (G.ρ γ).val * A s := ⟨B t * ((G.ρ γ).val * A s), ext_iff_mulVec.2 fun x => by
      simp only [← mulVec_mulVec]
      exact fix t _ fun v hv => by obtain ⟨v, m, rfl⟩ := List.mem_map.1 (le hv); exact G.E_smul γ v _ (mem s x v m)⟩
    refine hM.2 ⟨_, cechChainPushforward_mem (A := D) (φ := φ) (U' := (mp (A s) ⁻¹' U ·)) (fun x y h => inj s (inj_gl (G.ρ γ) (by simpa [hD] using congr(A t *ᵥ $h))))
      (st t) (γ • ·) (fun i x m => ?_) (by rwa [← comap_mul, hD, comap_mul, C.comap]), LinearMap.ext fun c => by simp [← mp_mul, hD]⟩
    rw [mem_preimage, ← mp_mul, hD, mp_mul]; exact C.smul γ i _ m
  have evM (t) (s : List G.V) : ev (s.map g) ∈ M t s.length :=
    hM.2 ⟨ev (s.map g), s.length_map g ▸ ev_mem (st t) (by simp [C.zero]) _, LinearMap.ext fun _ => by simp⟩
  obtain ⟨H, eH, H0, hH⟩ := map.exists_bdry down inv M (M · 0) (fun s t le =>
      have : M s ≤ M t := fun r a h => by convert func 1 s t (by simpa) r a h using 1; exact LinearMap.ext fun _ => by simp
      ⟨this, this 0⟩) (fun γ t a => ⟨fun r => func γ t _ (fun _ h => h) r a, func γ t _ (fun _ h => h) 0 a⟩) evM (evM · []) fun v t b r hr a h z => by
    obtain ⟨φ, hφ, rfl⟩ := hM.1 h
    obtain ⟨ψ, z, eq⟩ := hM.1 z
    have comm : ∀ φ : Ch k p _ I, bd (cechChainPushforward (A (v :: t)) id φ) = cechChainPushforward (A (v :: t)) id (bd φ) := fun φ => LinearMap.ext fun _ => by
      simp only [bd_apply, cechChainPushforward_apply, List.map_id]; exact congrArg φ (funext₂ fun _ _ => by simp only [cob_apply])
    obtain rfl : ψ = bd φ := LinearMap.ext fun c => by simpa [← mp_mul, e] using congr($(eq.trans (comm φ)) fun s x => c s (mp (B (v :: t)) x))
    subst eS
    obtain ⟨χ, h₁, h₂⟩ := (cov_bdry C.toCov sub b (e (v :: t)) (fun y => mem _ y v (by simp)) (fix _)).exact' (.inl rfl) hr φ hφ z
    exact ⟨_, hM.2 ⟨χ, h₁, rfl⟩, hM.2 ⟨_, h₂, by rw [comm, map_sub]⟩⟩
  have top : ∀ {r a}, a ∈ M [] r → a ∈ Cx X S U r := fun h => by
    obtain ⟨φ, hφ, rfl⟩ := hM.1 h; exact cechChainPushforward_mem (inj _) C.tube id (fun _ _ h => h) hφ
  have smul (γ : G.Γ) (a r) (h : a ∈ Cx X S U r) := cechChainPushforward_mem (r := r) (φ := a) (inj_gl (G.ρ γ)) C.tube (γ • ·) (C.smul γ) (by rwa [C.comap])
  exact map.exists_extend down inv (fun γ a => ⟨smul γ a, smul γ a 0⟩) (fun s => top (evM _ s)) (fun r hr l => C.exact' (.inr l) hr)
    (top (evM _ [])) eH H0 fun s b => (hH s b).imp top top

end ArtinSoluble.Z.K.PadicKroneckerClass
