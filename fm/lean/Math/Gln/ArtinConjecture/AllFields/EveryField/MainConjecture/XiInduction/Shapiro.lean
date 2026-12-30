import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.XiInduction.Monomial
noncomputable section
namespace ArtinAllFields.EF.MC.XiInduction
open ArtinSoluble ArtinSoluble.CA IsLocalRing Matrix
variable {p : ℕ} [Fact p.Prime] {K L : LimitField p} {Λ Λ' A ι κ α M : Type} [CommRing Λ] [CommRing Λ'] [CommRing A] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {S Z : Set (Place p)} {ρ : MatRep K.toSubgroup ι Λ} {χ : L.toSubgroup →* Λˣ}

scoped instance : Fintype (RelativeCosets K.toSubgroup L.toSubgroup) := .ofFinite _
scoped instance : DecidableEq (RelativeCosets K.toSubgroup L.toSubgroup) := Classical.decEq _

theorem isRep_kron (le : L.toSubgroup ≤ K.toSubgroup) (hS : IsStable K S) (hu : UnramOutside K L S) (h : ρ.IsRep Λ S)
    (k : (MatRep.ofChar χ).IsRep Λ S) : (kron ρ (mon _ χ)).IsRep Λ S := by
  have r := Selmer.isRep_induce' (.out le) hS hu k
  have e (g a b) : mon K.toSubgroup χ g a b = (MatRep.ofChar χ).induce (.out le) g (a, ()) (b, ()) := by
    rw [mon_eq, MatRep.induce_apply, ← mul_assoc]
    change _ = (MatRep.ofChar χ).extZero (a.out⁻¹ * g * b.out).1 () ()
    unfold MatRep.extZero; split_ifs <;> simp [MatRep.ofChar]
  refine ⟨h.p_mem, fun i j => ((h.cont i.1 j.1).mul (r.cont (i.2, ()) (j.2, ()))).congr fun g => by rw [kron_apply, e], fun g m => ?_⟩
  rw [← (kron ρ (mon _ χ)).map_one]; ext
  rw [kron_apply, kron_apply, e, e, h.unr g m, r.unr g m, map_one, map_one]

section
variable [AddCommGroup M] [Module Λ M] [Module A M] (le : L.toSubgroup ≤ K.toSubgroup)

theorem symbol_smul {J B} (h : IsSymbol A ((kron ρ (mon _ χ)).tensor M) J Z B) (g : K.toSubgroup) (z z' i a) :
    B (g • z, g • z') (i, g • a) = (χ (cc g a) : Λ) • mvec (ρ g) (fun k => B (z, z') (k, a)) i := by
  rw [h.equiv]; simp [mvec, Fintype.sum_prod_type, kron_apply, mon_apply, Finset.smul_sum, smul_smul, mul_comm]

theorem symbol_down {B} (h : IsSymbol A ((kron ρ (mon _ χ)).tensor M) (inertiaOff _ S) Z B) :
    IsSymbol A (((ρ.res le).twist χ).tensor M) (inertiaOff _ S) Z fun t i => B t (i, org) := by
  refine ⟨fun z z' n => by rw [h.zero z z' n]; rfl, fun z a z' b z'' c => by rw [← h.add z a z' b z'' c]; rfl, fun l z z' => funext fun i => ?_,
    fun z a l m => funext fun _ => congrFun (h.unr z a (Subgroup.inclusion le l) m) _,
    fun z a => .pi fun _ => ((h.cont z a).comp (f := Subgroup.inclusion le) (continuous_inclusion le)).apply _⟩
  have := symbol_smul h (Subgroup.inclusion le l) z z' i org
  rw [inclusion_smul_org_eq_org, apply_cc_inclusion_org] at this
  exact this.trans (by simp [mvec, Finset.smul_sum, smul_smul])

variable (hS : IsStable K S) (hZ : IsStable K Z) (hu : UnramOutside K L S)
include hS hZ hu

theorem symbol_up [Algebra A Λ] [IsScalarTower A Λ M] {b} (h : IsSymbol A (((ρ.res le).twist χ).tensor M) (inertiaOff _ S) Z b) :
    ∃ B ∈ (kron ρ (mon _ χ)).H1 A S Z M, (fun t i => B t (i, org)) = b := by
  obtain ⟨T, hT⟩ : ∃ T : K.toSubgroup → Place p × Place p → ι → M, ∀ s t, T s t = matVecLin M (ρ s) (b (s⁻¹ • t.1, s⁻¹ • t.2)) := ⟨_, fun _ _ => rfl⟩
  have mul (s l t) : T s t = (χ l : Λ) • T (s * Subgroup.inclusion le l) t := by
    have e (z : Place p) : s⁻¹ • z = l • (s * Subgroup.inclusion le l)⁻¹ • z := by simp [Subgroup.smul_def, mul_smul]
    rw [hT, hT, e, e, h.equiv, map_mul, matVecLin_apply (_ * _), matVec_mul, ← matVecLin_apply (ρ s), ← map_smul]
    congr 1; ext; simp [mvec, Finset.smul_sum, smul_smul]
  have hz (s : K.toSubgroup) (z) : s • z ∈ Z ↔ z ∈ Z := hZ.smul_mem_iff s.2
  refine ⟨(χ ⟨_, out_org_mem (K := K.toSubgroup)⟩ : Λ) • fun t (j : ι × RelativeCosets K.toSubgroup L.toSubgroup) => T j.2.out t j.1, Submodule.smul_mem _ _ ⟨fun z z' n => funext fun j => ?_,
    fun z a z' a' z'' a'' => funext fun j => ?_, fun g z z' => funext fun ⟨i, a⟩ => ?_, fun z a g m => funext fun j => ?_, fun z a => .pi fun j => ?_⟩,
    funext fun t => ?_⟩
  · rw [hT, h.zero _ _ (by simpa only [hz] using n), map_zero]; rfl
  · simp only [hT, Pi.add_apply, ← h.add _ ((hz j.2.out⁻¹ _).2 a) _ ((hz j.2.out⁻¹ _).2 a') _ ((hz j.2.out⁻¹ _).2 a''), map_add]
  · obtain ⟨a, rfl⟩ := MulAction.surjective g a
    have : T (g * a.out) (g • z, g • z') = mvec (ρ g) (T a.out (z, z')) := by simp [hT, matVec_mul, mul_smul]
    dsimp only
    rw [mul _ (cc g a), show (g • a).out * Subgroup.inclusion le (cc g a) = g * a.out from Subtype.ext (by simp [cc, mul_assoc]), this]
    simp [mvec, Fintype.sum_prod_type, kron_apply, mon_apply, Finset.smul_sum, smul_smul, mul_comm]
  · obtain ⟨l, hl, e⟩ := Selmer.conj_inertia hS hu m j.2.out.2
    rw [hT, show j.2.out⁻¹ • g • z = l • j.2.out⁻¹ • z by simp [Subgroup.smul_def, e, mul_smul], h.unr _ ((hz _ _).2 a) l hl, map_zero]; rfl
  · refine ((((Selmer.isCont_glue (A := A) (.out le) (fun g => b (j.2.out⁻¹ • z, g • z)) fun k hk => ?_).comp
      (f := fun g : K.toSubgroup => j.2.out⁻¹ * g) (by fun_prop)).map ((matVecLin M (ρ j.2.out)).restrictScalars A)).apply j.1).congr fun g => by
        simp [hT, Subgroup.smul_def, mul_smul]
    refine ((IsCont.const (b (j.2.out⁻¹ • z, k • z))).add (h.cont _ (hZ k hk z a))).congr fun l => ?_
    rw [mul_smul]
    exact h.add _ ((hz _ _).2 a) _ (hZ k hk z a) _ (hZ _ (le l.2) _ (hZ k hk z a))
  · have := mul 1 ⟨_, out_org_mem (K := K.toSubgroup)⟩ t
    rw [one_mul] at this
    exact this.symm.trans (by simp [hT])

theorem presents_down [Algebra A Λ] {D : Matrix α κ Λ} {u} (P : Presents ((kron ρ (mon _ χ)).H1 A S Z) D u) :
    Presents (((ρ.res le).twist χ).H1 A S Z) D fun t => (u t).submatrix (·, org) id := fun M _ _ _ _ => by
  refine Set.BijOn.comp (g := fun (B : _ → _ → M) t i => B t (i, org)) ?_ (P M)
  refine ⟨fun B h => symbol_down le h, fun B h B' h' e => ?_, fun b h => symbol_up le hS hZ hu h⟩
  ext ⟨z, z'⟩ ⟨i, a⟩
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq K.toSubgroup org a
  rw [← smul_inv_smul g z, ← smul_inv_smul g z', symbol_smul h, symbol_smul h']
  exact congr(_ • mvec _ ($e _) _)
end

variable [IsCNL Λ] [IsCNL Λ'] (h : ρ.IsRep Λ S) (l : Ultrafilter α) (x : α → MonoidAlgebra ℤ K.toSubgroup)
include h

theorem lim_linear [Algebra Λ Λ'] [IsLocalHom (algebraMap Λ Λ')] {V : MatRep K.toSubgroup κ Λ'} (Φ : Matrix ι ι Λ →ₗ[Λ] Matrix κ κ Λ')
    (e : ∀ g, Φ (ρ g) = V g) : V.lim Λ' l x = Φ (ρ.lim Λ l x) := by
  have k (y) : Φ (ρ.alg y) = V.alg y := by
    induction y using MonoidAlgebra.induction_linear with
    | single g n => simp only [Selmer.alg_single, Int.cast_smul_eq_zsmul, map_zsmul, e]
    | _ => simp [*]
  have := ((h.cont.tends_lim h.p_mem l x).map Φ).extend (B := Λ') (by simp only [ringJacobson_eq_maximalIdeal]; exact map_nonunit _)
  simp only [k] at this
  exact (Classical.epsilon_spec (p := Tends Λ' l.toFilter fun t => V.alg (x t)) ⟨_, this⟩).unique this

theorem lim_map (φ : Λ →+* Λ') [k : IsLocalHom φ] : (ρ.map φ).lim Λ' l x = (ρ.lim Λ l x).map φ := by
  obtain ⟨_, rfl⟩ : ∃ _ : Algebra Λ Λ', φ = algebraMap Λ Λ' := ⟨φ.toAlgebra, rfl⟩
  exact lim_linear h l x (Algebra.linearMap Λ Λ').mapMatrix fun _ => rfl

variable (L) in
theorem exists_lim (le : L.toSubgroup ≤ K.toSubgroup) (f : Λ →+* A) : ∃ y : Matrix ι ι (MonoidAlgebra A K.toSubgroup),
    (∀ i j, ev (1 : K.toSubgroup →* A) (y i j) = f (ρ.lim Λ l x i j)) ∧ ∀ {τ : Type} [Fintype τ] [DecidableEq τ] (W : MatRep K.toSubgroup τ Λ),
      (∀ g, g.1 ∈ L → W g = 1) → ∀ i j a b, ev (W.map f) (y i j) a b = f ((kron ρ W).lim Λ l x (i, a) (j, b)) := by
  have r := isRep_kron (S := .univ) (χ := 1) le (fun _ _ _ _ => trivial) (fun _ n => absurd trivial n) (h.mono S.subset_univ)
    (.ofChar h.p_mem (.const 1) fun _ _ => rfl)
  obtain ⟨Z, e⟩ : ∃ Z : ι → ι → RelativeCosets K.toSubgroup L.toSubgroup → Λ, ∀ {τ : Type} [Fintype τ] [DecidableEq τ] (V : MatRep K.toSubgroup τ Λ) (π : τ → ι)
      (w : RelativeCosets K.toSubgroup L.toSubgroup → τ → τ → Λ), (∀ g a b, V g a b = ρ g (π a) (π b) * w g a b) →
      ∀ a b, V.lim Λ l x a b = ∑ q, Z (π a) (π b) q * w q a b := by
    refine ⟨fun i j q => (kron ρ (mon _ (1 : L.toSubgroup →* Λˣ))).lim Λ l x (i, q) (j, org), fun V π w e a b => ?_⟩
    have : IsLocalHom (algebraMap Λ Λ) := ⟨fun _ => id⟩
    rw [lim_linear (V := V) r l x ⟨⟨fun Z => of fun a b => ∑ q, Z (π a, q) (π b, org) * w q a b, fun _ _ => by ext; simp [add_mul, Finset.sum_add_distrib]⟩,
      fun _ _ => by ext; simp [Finset.mul_sum, mul_assoc]⟩ fun g => by ext; simp [kron_apply, mon_apply, e, org]]
    rfl
  refine ⟨of fun i j => ∑ q, .single q.out (f (Z i j q)), fun i j => ?_, fun W k i j a b => ?_⟩
  · rw [e ρ id 1 (by simp)]; simp
  · rw [e (kron ρ W) Prod.fst (fun q a b => W q.out a.2 b.2) fun g a b => ?_]
    · simp [Matrix.sum_apply]
    obtain ⟨n, e⟩ := QuotientGroup.mk_out_eq_mul (L.toSubgroup.subgroupOf K.toSubgroup) g
    rw [e, map_mul, k n n.2, mul_one]; rfl

end ArtinAllFields.EF.MC.XiInduction
