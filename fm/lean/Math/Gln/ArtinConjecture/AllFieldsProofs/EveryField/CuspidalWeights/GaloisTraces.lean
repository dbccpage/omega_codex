import Gln.ArtinConjecture.AllFieldsProofs.EveryField.CuspidalWeights.ClassicalPointOrigin
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.CuspidalBalanced.UnramifiedFactorisation
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.CuspidalBalanced.SmallElements
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.CuspidalBalanced.FrobeniusOrbit
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Measures
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.ClassicalPointWeights.Zero
open ArtinAllFields ArtinAllFields.EF.Sh ArtinAllFields.Gal IsLocalRing Filter Topology

variable {p : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ}
  {A Λ O : Type} [CommRing A] [CommRing Λ] [IsLocalRing Λ] [Algebra ℤ_[p] Λ] {φ : A →+* Λ} {𝔷 : Ideal A}
  {P : GPt F n Λ} {e : Eig (n + 1) S Λ}

theorem mat_mul' (rep : IsRep S P) (g h : F.G) : P.mat (g * h) = P.mat g * P.mat h := by
  show toMat P.t (P.x (g * h)).y = toMat P.t (P.x g).y * toMat P.t (P.x h).y
  rw [rep.repIsFlagged.mul, groupMul_y_eq_algebraMul, toMat_orderMul]

theorem mat_one' (rep : IsRep S P) : P.mat 1 = 1 := by
  show toMat P.t (P.x 1).y = 1
  rw [rep.repIsFlagged.one, El.one_y, toMat_one]

def rho (rep : IsRep S P) : ArtinSoluble.MatRep F.G (Fin (n + 1)) Λ where
  toFun := P.mat
  map_one' := mat_one' rep
  map_mul' := mat_mul' rep

theorem rho_apply (rep : IsRep S P) (g : F.G) : rho rep g = P.mat g := rfl

theorem mat_inertia (rep : IsRep S P) {g : F.G} (hg : g ∈ ArtinSoluble.inertiaOff F.G S.set) : P.mat g = 1 := by
  show toMat P.t (P.x g).y = 1
  rw [rep.repIsFlagged.unr g hg, El.one_y, toMat_one]

theorem mat_tau (rep : IsRep S P) (v : Tame S) :
    P.mat (tau v.1.1) = 1 + ∑ i : Fin (n + 1), P.η v.1.1 i • (P.mat (frob v.1.1) - 1) ^ (i : ℕ) := by
  have hm : ∀ y, Ot.mat P.t (Ot.of P.t y) = toMat P.t y := fun y => rfl
  show toMat P.t (P.x (tau v.1.1)).y = _
  rw [rep.chart v, ← hm, map_add, map_add, hm 1, toMat_one, orderPolyShift, map_sum, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul, map_smul, Ot.of_opow, map_pow, hm]
  congr 2
  rw [← hm, map_sub, map_sub, hm, hm, toMat_one]
  rfl

theorem mat_near (rep : IsRep S P) (m : ℕ) (g : F.G) :
    ∀ᶠ g' in 𝓝 g, ∀ i k, P.mat g' i k - P.mat g i k ∈ maximalIdeal Λ ^ m := by
  refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun k => ?_
  obtain ⟨N, -, -, hN⟩ := rep.repIsFlagged.cont_y i k
  filter_upwards [hN m g] with g' hg'
  have h1 : (P.x g').y i k - (P.x g).y i k ∈ maximalIdeal Λ ^ m := by
    have h2 : (Ring.jacobson Λ ^ m • N : Submodule Λ Λ) ≤ maximalIdeal Λ ^ m := by
      refine Submodule.smul_le.2 fun r hr x _ => ?_
      rw [Ring.jacobson_eq_sInf_isMaximal] at hr
      have h3 : sInf {I : Ideal Λ | I.IsMaximal} ≤ maximalIdeal Λ := sInf_le (IsLocalRing.maximalIdeal.isMaximal Λ)
      exact Ideal.mul_mem_right _ _ (Ideal.pow_right_mono h3 m hr)
    exact h2 hg'
  show toMat P.t (P.x g').y i k - toMat P.t (P.x g).y i k ∈ _
  rw [toMat_apply, toMat_apply, ← mul_sub]
  exact Ideal.mul_mem_left _ _ h1

def modHom (rep : IsRep S P) (m : ℕ) : F.G →* Matrix (Fin (n + 1)) (Fin (n + 1)) (Λ ⧸ maximalIdeal Λ ^ m) :=
  ((Ideal.Quotient.mk (maximalIdeal Λ ^ m)).mapMatrix.toMonoidHom).comp (rho rep)

def cong (rep : IsRep S P) (m : ℕ) : Subgroup F.G := (modHom rep m).ker

theorem mem_cong (rep : IsRep S P) {m : ℕ} {g : F.G} :
    g ∈ cong rep m ↔ (Ideal.Quotient.mk (maximalIdeal Λ ^ m)).mapMatrix (P.mat g) = 1 := Iff.rfl

theorem cong_open (rep : IsRep S P) (m : ℕ) : IsOpen (cong rep m : Set F.G) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  filter_upwards [mat_near rep m 1] with g hg
  refine (mem_cong rep).2 ?_
  ext i k
  have h := hg i k
  rw [mat_one' rep] at h
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Ideal.Quotient.eq.2 h]
  by_cases hik : i = k <;> simp [Matrix.one_apply, hik]

def congField (rep : IsRep S P) (m : ℕ) : ArtinSoluble.LimitField p :=
  ⟨(cong rep m).map F.G.subtype, F.K.isOpen.isOpenMap_subtype_val _ (cong_open rep m)⟩

theorem exists_frob (rep : IsRep S P) (g : F.G) (m : ℕ) : ∃ v : F.Prime, v ∉ S.primes ∧
    (P.mat g).charpoly.map (Ideal.Quotient.mk (maximalIdeal Λ ^ m)) =
      (P.mat (frob v)).charpoly.map (Ideal.Quotient.mk (maximalIdeal Λ ^ m)) := by
  obtain ⟨q, hq, -, -, hS, -, -, -, hM⟩ := ArtinSoluble.chebotarev (K := F.K) S.isLevel.toIsPrimeSet (g := (g : ArtinSoluble.𝔾 p)) g.2
    (Set.countable_singleton (congField rep m))
  obtain ⟨-, h, hh, heq⟩ := hM _ rfl
  have hv : F.prime q.w ∉ S.primes := by
    intro hv
    have h1 : (F.prime q.w).place ∈ S.set := (S.mem_primes).1 hv
    obtain ⟨a, -, ha⟩ := (F.prime_eq_iff).1 (F.prime_place (F.prime q.w))
    exact hS a (ha ▸ h1)
  obtain ⟨ψ, hψ, hc⟩ := ArtinAllFieldsProofs.UnramifiedFrobeniusCharpoly.frob_at (rho rep) (u := F.prime q.w) (w := q.w) rfl
  refine ⟨_, hv, ?_⟩
  have hc' : (P.mat ψ).charpoly = (P.mat (frob (F.prime q.w))).charpoly := by
    obtain ⟨ψ', hψ', -⟩ := ArtinAllFieldsProofs.UnramifiedFrobeniusCharpoly.frob_at (rho rep) (u := F.prime q.w) (w := q.w) rfl
    obtain ⟨a, ha, e⟩ := (F.prime_eq_iff).1 (F.prime_place (F.prime q.w))
    have hf := (ArtinAllFieldsProofs.UnramifiedFrobeniusCharpoly.frob_spec (F.prime q.w)).smul (g := a⁻¹) (inv_mem ha)
    rw [← e, smul_smul, inv_mul_cancel, one_smul, inv_inv] at hf
    have hi := (hψ.isFrob_iff).1 hf
    have h1 : P.mat (ψ⁻¹ * ((⟨a, ha⟩ : F.G)⁻¹ * frob (F.prime q.w) * ⟨a, ha⟩)) = 1 :=
      mat_inertia rep ⟨q.w, (by simpa using hS 1), by simpa using hi.1⟩
    have h2 : P.mat ψ = P.mat (⟨a, ha⟩ : F.G)⁻¹ * P.mat (frob (F.prime q.w)) * P.mat ⟨a, ha⟩ := by
      rw [← mat_mul' rep, ← mat_mul' rep, ← mul_one (P.mat ψ), ← h1, ← mat_mul' rep, mul_inv_cancel_left]
    rw [h2, Matrix.charpoly_mul_comm, ← mul_assoc, ← mat_mul' rep, mul_inv_cancel, mat_one' rep, one_mul]
  rw [← hc']
  have hF : ArtinSoluble.Place.IsFrob F.G q.w q.φ := hq.isFrob
  have hi := (hψ.isFrob_iff).1 hF
  have h1 : P.mat (ψ⁻¹ * ⟨q.φ, hF.1⟩) = 1 := mat_inertia rep ⟨q.w, (by simpa using hS 1), by simpa using hi.1⟩
  have h2 : P.mat (⟨q.φ, hF.1⟩ : F.G) = P.mat ψ := by
    rw [← mul_one (P.mat ψ), ← h1, ← mat_mul' rep, mul_inv_cancel_left]
  have h3 : (Ideal.Quotient.mk (maximalIdeal Λ ^ m)).mapMatrix (P.mat ψ) =
      (Ideal.Quotient.mk (maximalIdeal Λ ^ m)).mapMatrix (P.mat g) := by
    have h4 : (⟨q.φ, hF.1⟩ : F.G) = g * h := Subtype.ext (by
      show q.φ = (g : ArtinSoluble.𝔾 p) * (h : ArtinSoluble.𝔾 p)
      rw [show (h : ArtinSoluble.𝔾 p) = (g : ArtinSoluble.𝔾 p)⁻¹ * q.φ from heq, mul_inv_cancel_left])
    rw [← h2, h4, mat_mul' rep, map_mul, (mem_cong rep).1 hh, mul_one]
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_map]
  exact congrArg Matrix.charpoly h3.symm

theorem charpoly_coeff_eq (M : Matrix (Fin (n + 1)) (Fin (n + 1)) Λ) (j : ℕ) :
    M.charpoly.coeff j = M.charpolyRev.coeff (Polynomial.revAt (n + 1) j) := by
  rw [← Matrix.reverse_charpoly, Polynomial.coeff_reverse, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, Polynomial.revAt_invol]

theorem stable_zSet : Ext.Stable (valRing e) (zSet φ 𝔷 e) where
  smul z hz v hv := by
    induction hz using AddSubgroup.closure_induction with
    | mem z h =>
      obtain ⟨a, ha, y, hy, rfl⟩ := h
      exact AddSubgroup.subset_closure ⟨a, ha, y * v, mul_mem hy hv, (mul_assoc _ _ _).symm⟩
    | zero => rw [zero_mul]; exact zero_mem _
    | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
    | neg x _ hx => rw [neg_mul]; exact neg_mem hx
  mul z hz w hw := by
    induction hz using AddSubgroup.closure_induction with
    | zero => rw [zero_mul]; exact zero_mem _
    | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
    | neg x _ hx => rw [neg_mul]; exact neg_mem hx
    | mem z h =>
      obtain ⟨a, ha, y, hy, rfl⟩ := h
      induction hw using AddSubgroup.closure_induction with
      | zero => rw [mul_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
      | neg x _ hx => rw [mul_neg]; exact neg_mem hx
      | mem w h =>
        obtain ⟨b, hb, y', hy', rfl⟩ := h
        exact AddSubgroup.subset_closure ⟨a * b, Ideal.mul_mem_right _ _ ha, y * y', mul_mem hy hy', by rw [map_mul]; ring⟩

abbrev Rb (φ : A →+* Λ) (𝔷 : Ideal A) (e : Eig (n + 1) S Λ) : Subring Λ :=
  Ext.approximableSubring₂ (I := maximalIdeal Λ) (stable_zSet (φ := φ) (𝔷 := 𝔷) (e := e))

theorem coeff_mem (rep : IsRep S P) (of : e.BelongsTo₂ P) (g : F.G) (j : ℕ) : (P.mat g).charpoly.coeff j ∈ Rb φ 𝔷 e := by
  intro m
  obtain ⟨v, hv, h⟩ := exists_frob rep g m
  refine ⟨(P.mat (frob v)).charpoly.coeff j, ?_, ?_⟩
  · rw [charpoly_coeff_eq, ← of.hecke v hv]
    exact Subring.subset_closure (Or.inl (Or.inr ⟨v, hv, _, rfl⟩))
  · refine (Ext.mem_near _ _).2 ⟨0, zero_mem _, _, ?_, zero_add _⟩
    have := congrArg (fun q : Polynomial _ => q.coeff j) h
    simp only [Polynomial.coeff_map] at this
    exact Ideal.Quotient.eq.1 this

theorem trace_mem (rep : IsRep S P) (of : e.BelongsTo₂ P) (g : F.G) : (P.mat g).trace ∈ Rb φ 𝔷 e := by
  rw [Matrix.trace_eq_neg_charpoly_coeff]
  exact neg_mem (coeff_mem rep of g _)

theorem z_mul_near {a : A} (ha : a ∈ 𝔷) {r : Λ} (hr : r ∈ Rb φ 𝔷 e) (m : ℕ) :
    φ a * r ∈ Ext.near (zSet φ 𝔷 e) (maximalIdeal Λ) m := by
  obtain ⟨x, hx, hrx⟩ := hr m
  obtain ⟨z, hz, u, hu, he⟩ := (Ext.mem_near _ _).1 hrx
  refine (Ext.mem_near _ _).2 ⟨φ a * x + φ a * z, add_mem (AddSubgroup.subset_closure ⟨a, ha, x, hx, rfl⟩) ?_, φ a * u,
    Ideal.mul_mem_left _ _ hu, by rw [show r = x + (z + u) by rw [he]; ring]; ring⟩
  exact stable_zSet.mul _ (AddSubgroup.subset_closure ⟨a, ha, 1, one_mem _, mul_one _⟩) _ hz

variable [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

def tr (rep : IsRep S P) (of : e.BelongsTo₂ P) (X : Rb φ 𝔷 e →+* O) (g : F.G) : O := X ⟨(P.mat g).trace, trace_mem rep of g⟩

def stab (rep : IsRep S P) (of : e.BelongsTo₂ P) (X : Rb φ 𝔷 e →+* O) (m : ℕ) : Subgroup F.G where
  carrier := {h | ∀ g, tr rep of X (g * h) - tr rep of X g ∈ maximalIdeal O ^ m}
  one_mem' g := by rw [mul_one, sub_self]; exact zero_mem _
  mul_mem' {a b} ha hb g := by
    rw [show tr rep of X (g * (a * b)) - tr rep of X g =
      (tr rep of X (g * a * b) - tr rep of X (g * a)) + (tr rep of X (g * a) - tr rep of X g) by rw [mul_assoc]; ring]
    exact add_mem (hb _) (ha g)
  inv_mem' {a} ha g := by
    have := ha (g * a⁻¹)
    rw [inv_mul_cancel_right] at this
    rw [← neg_sub]
    exact neg_mem this

theorem tr_conj (rep : IsRep S P) (of : e.BelongsTo₂ P) (X : Rb φ 𝔷 e →+* O) (x g : F.G) :
    tr rep of X (x * g * x⁻¹) = tr rep of X g := by
  refine congrArg X (Subtype.ext ?_)
  show (P.mat (x * g * x⁻¹)).trace = (P.mat g).trace
  rw [mat_mul' rep, mat_mul' rep, Matrix.trace_mul_cycle, ← mat_mul' rep, inv_mul_cancel, mat_one' rep, one_mul]

theorem stab_normal (rep : IsRep S P) (of : e.BelongsTo₂ P) (X : Rb φ 𝔷 e →+* O) (m : ℕ) : (stab rep of X m).Normal :=
  ⟨fun h hh x g => by
    rw [← tr_conj rep of X x⁻¹ (g * (x * h * x⁻¹)), ← tr_conj rep of X x⁻¹ g,
      show x⁻¹ * (g * (x * h * x⁻¹)) * x⁻¹⁻¹ = x⁻¹ * g * x⁻¹⁻¹ * h by group]
    exact hh _⟩

theorem tau_mem_stab (rep : IsRep S P) (of : e.BelongsTo₂ P) (η : ∀ v i, e.η v i ∈ φ '' (𝔷 : Set A)) (X : Rb φ 𝔷 e →+* O)
    (hX : ∀ m, ∃ k, ∀ a : Rb φ 𝔷 e, (a : Λ) ∈ Ext.near (zSet φ 𝔷 e) (maximalIdeal Λ) k → X a ∈ maximalIdeal O ^ m)
    (v : Tame S) (m : ℕ) : tau v.1.1 ∈ stab rep of X m := by
  intro g
  have hpow : ∀ (i : ℕ) (g : F.G), (P.mat g * (P.mat (frob v.1.1) - 1) ^ i).trace ∈ Rb φ 𝔷 e := by
    intro i
    induction i with
    | zero => intro g; rw [pow_zero, mul_one]; exact trace_mem rep of g
    | succ i ih =>
      intro g
      rw [pow_succ', ← mul_assoc, mul_sub, mul_one, sub_mul, Matrix.trace_sub, ← mat_mul' rep]
      exact sub_mem (ih _) (ih _)
  obtain ⟨k, hk⟩ := hX m
  unfold tr
  rw [← map_sub]
  refine hk _ ?_
  show (P.mat (g * tau v.1.1)).trace - (P.mat g).trace ∈ _
  rw [mat_mul' rep, mat_tau rep, mul_add, mul_one, Matrix.trace_add, add_sub_cancel_left, Finset.mul_sum, Matrix.trace_sum]
  refine sum_mem fun i _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  obtain ⟨a, ha, hae⟩ := η v i
  rw [← congrFun (of.η v) i, ← hae]
  exact z_mul_near ha (hpow _ g) _

theorem stab_open (rep : IsRep S P) (of : e.BelongsTo₂ P) (X : Rb φ 𝔷 e →+* O)
    (hX : ∀ m, ∃ k, ∀ a : Rb φ 𝔷 e, (a : Λ) ∈ Ext.near (zSet φ 𝔷 e) (maximalIdeal Λ) k → X a ∈ maximalIdeal O ^ m)
    (m : ℕ) : IsOpen (stab rep of X m : Set F.G) := by
  obtain ⟨k, hk⟩ := hX m
  refine Subgroup.isOpen_mono (H₁ := cong rep k) (fun h hh g => ?_) (cong_open rep k)
  unfold tr
  rw [← map_sub]
  refine hk _ ((Ext.mem_near _ _).2 ⟨0, zero_mem _, _, ?_, zero_add _⟩)
  show (P.mat (g * h)).trace - (P.mat g).trace ∈ _
  rw [← Ideal.Quotient.eq, AddMonoidHom.map_trace, AddMonoidHom.map_trace]
  refine congrArg Matrix.trace ?_
  show (Ideal.Quotient.mk (maximalIdeal Λ ^ k)).mapMatrix (P.mat (g * h)) = (Ideal.Quotient.mk (maximalIdeal Λ ^ k)).mapMatrix (P.mat g)
  rw [mat_mul' rep, map_mul, (mem_cong rep).1 hh, mul_one]

theorem stab_unram (rep : IsRep S P) (dp : S.IsDeep) (of : e.BelongsTo₂ P) (η : ∀ v i, e.η v i ∈ φ '' (𝔷 : Set A))
    (X : Rb φ 𝔷 e →+* O)
    (hX : ∀ m, ∃ k, ∀ a : Rb φ 𝔷 e, (a : Λ) ∈ Ext.near (zSet φ 𝔷 e) (maximalIdeal Λ) k → X a ∈ maximalIdeal O ^ m)
    (m : ℕ) {w : ArtinSoluble.Place p} (hw : w ∉ ArtinSoluble.pPlaces p) {x : F.G} (hx : (x : ArtinSoluble.𝔾 p) ∈ w.I) : x ∈ stab rep of X m := by
  by_cases hS : w ∈ S.set
  · obtain ⟨a, ha, e'⟩ := (F.prime_eq_iff).1 (F.prime_place (F.prime w))
    have hP : (F.prime w).place ∉ ArtinSoluble.pPlaces p := by
      intro h
      have h1 := (ArtinAllFieldsProofs.UnramifiedFrobeniusCharpoly.B.isPrimeSet_pPlaces F.K).stable a⁻¹ (inv_mem ha) _ h
      rw [← e', inv_smul_smul] at h1
      exact hw h1
    have hmem : (F.prime w).place ∈ S.set := e' ▸ S.isLevel.toIsPrimeSet.stable a ha w hS
    let v : Tame S := ⟨⟨F.prime w, S.mem_primes.2 hmem⟩, hP⟩
    have hmov : (F.prime w).place.IsMoving := ((dp _ hmem).resolve_left hP).1
    have hmap : IsOpen (((stab rep of X m).map F.G.subtype : Subgroup (ArtinSoluble.𝔾 p)) : Set (ArtinSoluble.𝔾 p)) :=
      F.K.isOpen.isOpenMap_subtype_val _ (stab_open rep of X hX m)
    have hle := ArtinSoluble.Place.IsTau.I_le (K := F.K) hmov (isTau_tau (v := F.prime w) hP).1 (Subgroup.isClosed_of_isOpen _ hmap)
      ⟨tau (F.prime w), tau_mem_stab rep of η X hX v m, rfl⟩
    have hax : a * (x : ArtinSoluble.𝔾 p) * a⁻¹ ∈ (F.prime w).place.I ⊓ F.G :=
      Subgroup.mem_inf.2 ⟨e' ▸ ArtinSoluble.Place.conj_mem_I_smul.2 hx, F.G.mul_mem (F.G.mul_mem ha x.2) (F.G.inv_mem ha)⟩
    obtain ⟨y, hy, hye⟩ := hle hax
    have : x = (⟨a, ha⟩ : F.G)⁻¹ * y * (⟨a, ha⟩ : F.G)⁻¹⁻¹ := Subtype.ext (by
      show (x : ArtinSoluble.𝔾 p) = a⁻¹ * (y : ArtinSoluble.𝔾 p) * a⁻¹⁻¹
      rw [show (y : ArtinSoluble.𝔾 p) = a * x * a⁻¹ from hye]; group)
    rw [this]
    exact (stab_normal rep of X m).conj_mem y hy _
  · intro g
    have h1 : P.mat (g * x) = P.mat g := by rw [mat_mul' rep, mat_inertia rep ⟨w, hS, hx⟩, mul_one]
    unfold tr
    rw [← map_sub]
    convert zero_mem (maximalIdeal O ^ m)
    convert map_zero X
    exact Subtype.ext (by show (P.mat (g * x)).trace - (P.mat g).trace = 0; rw [h1, sub_self])

theorem tr_nhds (D : Num F) (rep : IsRep S P) (dp : S.IsDeep) (of : e.BelongsTo₂ P) (η : ∀ v i, e.η v i ∈ φ '' (𝔷 : Set A))
    (X : Rb φ 𝔷 e →+* O)
    (hX : ∀ m, ∃ k, ∀ a : Rb φ 𝔷 e, (a : Λ) ∈ Ext.near (zSet φ 𝔷 e) (maximalIdeal Λ) k → X a ∈ maximalIdeal O ^ m)
    (m : ℕ) : ∃ M : Set ArtinSoluble.GQ, IsOpen M ∧ (1 : ArtinSoluble.GQ) ∈ M ∧
      ∀ h ∈ M, ∀ hg : ArtinSoluble.ofAbsGaloisRat p h ∈ F.G, ∀ g : F.G, tr rep of X (g * ⟨_, hg⟩) - tr rep of X g ∈ maximalIdeal O ^ m := by
  have hK : ArtinSoluble.IsFixedField F.K.toSubgroup := fun g hg => by
    show g ∈ (F.K : Subgroup (ArtinSoluble.𝔾 p))
    rw [D.eq]
    show ArtinSoluble.toAbsoluteGalois p g ∈ D.fld.fixingSubgroup
    rw [hg]
    exact one_mem _
  let L : ArtinSoluble.LimitField p := ⟨(stab rep of X m).map F.G.subtype, F.K.isOpen.isOpenMap_subtype_val _ (stab_open rep of X hX m)⟩
  have hun : ArtinSoluble.UnramOutside F.K.toSubgroup L.toSubgroup (ArtinSoluble.pPlaces p) :=
    fun w hw g hg => ⟨⟨g, hg.2⟩, stab_unram rep dp of η X hX m hw hg.1, rfl⟩
  have hL := ArtinSoluble.isFixedField_of_unramOutside hK (ArtinAllFieldsProofs.UnramifiedFrobeniusCharpoly.B.isPrimeSet_pPlaces F.K) (fun w hw => ⟨p, hw⟩) hun
  refine ⟨(L.toSubgroup.comap (ArtinSoluble.ofAbsGaloisRat p) : Set ArtinSoluble.GQ), ArtinSoluble.FixedSeq.isOpen_comap hL,
    (Subgroup.one_mem _ : (1 : ArtinSoluble.GQ) ∈ L.toSubgroup.comap (ArtinSoluble.ofAbsGaloisRat p)), fun h hh hhG g => ?_⟩
  obtain ⟨y, hy, e'⟩ := hh
  rw [show (⟨ArtinSoluble.ofAbsGaloisRat p h, hhG⟩ : F.G) = y from Subtype.ext e'.symm]
  exact hy g

end ArtinAllFieldsProofs.ClassicalPointWeights.Zero
