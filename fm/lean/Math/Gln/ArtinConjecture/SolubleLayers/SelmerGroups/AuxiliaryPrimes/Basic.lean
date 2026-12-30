import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.AuxiliaryPrimesDefs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
namespace ArtinSoluble.Aux
set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {S T Q Q' : Set (Place p)} {𝒜 ℬ : Set (𝔾 p)}
  {N : Subgroup (𝔾 p)} {A : Type} [AddCommGroup A] [TopologicalSpace A]

theorem Generates.mono (h : Generates N 𝒜) (hB : ∀ g ∈ 𝒜, g ∈ N → g ∈ ℬ) : Generates N ℬ :=
  le_trans h (Subgroup.topologicalClosure_mono (Subgroup.closure_mono fun g hg => ⟨hB g hg.1 hg.2, hg.2⟩))

theorem Generates.of_dense (h : (N : Set (𝔾 p)) ⊆ closure (𝒜 ∩ N)) : Generates N 𝒜 :=
  fun _ hg => closure_mono Subgroup.subset_closure (h hg)

theorem Generates.of_mul (h : ∀ g ∈ N, ∃ a ∈ N, a ∈ 𝒜 ∧ g * a ∈ 𝒜) : Generates N 𝒜 := fun g hg => by
  obtain ⟨a, ha, h1, h2⟩ := h g hg
  refine Subgroup.le_topologicalClosure _ ((Subgroup.mul_mem_cancel_right _ (x := a) ?_).1 ?_)
  exacts [Subgroup.subset_closure ⟨h1, ha⟩, Subgroup.subset_closure ⟨h2, mul_mem hg ha⟩]

theorem Generates.compl {M : Subgroup (𝔾 p)} (h : ¬ N ≤ M) : Generates N (M : Set (𝔾 p))ᶜ := by
  obtain ⟨a, ha, h1⟩ := SetLike.not_le_iff_exists.1 h
  refine fun g hg => Subgroup.le_topologicalClosure _ ?_
  by_cases hM : g ∈ M
  · refine (Subgroup.mul_mem_cancel_right _ (x := a) ?_).1 ?_
    exacts [Subgroup.subset_closure ⟨h1, ha⟩,
      Subgroup.subset_closure ⟨fun h => h1 ((M.mul_mem_cancel_left hM).1 h), mul_mem hg ha⟩]
  · exact Subgroup.subset_closure ⟨hM, hg⟩

theorem IsAux.disjoint (h : IsAux K T 𝒜 Q) : Disjoint T Q :=
  Set.disjoint_right.2 fun w hw => by simpa using h.avoid w hw 1

theorem IsAux.isMoving (h : IsAux K T 𝒜 Q) {w : Place p} (hw : w ∈ Q) : w.IsMoving := by
  obtain ⟨q, -, ⟨g, -, rfl⟩, hq, -⟩ := h.frob w hw
  exact Place.isMoving_smul.2 hq.moving

theorem IsAux.frob_conj (h : IsAux K T 𝒜 Q) {w : Place p} (hw : w ∈ Q) {φ : 𝔾 p} (hφ : w.IsFrob K φ) :
    ∃ a ∈ 𝒜, a ∈ K ∧ ∃ g ∈ K, (g * a * g⁻¹)⁻¹ * φ ∈ ramKer K T := by
  obtain ⟨q, -, ⟨g, hg, rfl⟩, hq, -, ⟨a, ha, haK, e⟩, -⟩ := h.frob w hw
  refine ⟨a, ha, haK, g, hg, ?_⟩
  convert mul_mem (conj_mem_ramKer hg e)
    (I_le_ramKer _ (Set.disjoint_right.1 h.disjoint hw) ((hq.isFrob.smul hg).isFrob_iff.1 hφ)) using 1
  group

theorem IsAux.cl_frob (h : IsAux K T 𝒜 Q) {w : Place p} (hw : w ∈ Q) {φ : 𝔾 p} (hφ : w.IsFrob K φ) :
    ∃ a ∈ 𝒜, a ∈ K ∧ ∀ S ⊆ T, cl K S φ = cl K S a := by
  obtain ⟨a, ha, haK, g, hg, e⟩ := h.frob_conj hw hφ
  refine ⟨a, ha, haK, fun S hS => ?_⟩
  have := (cl_coe (S := S) ((⟨g, hg⟩ * ⟨a, haK⟩ * ⟨g, hg⟩⁻¹)⁻¹ * ⟨φ, hφ.mem⟩ : K.toSubgroup)).symm.trans
    (cl_eq_one_of_mem_ramKer (ramKer_mono le_rfl hS e))
  simp only [map_mul, map_inv, mul_inv_cancel_comm, inv_mul_eq_one] at this
  rw [cl_of_mem hφ.mem, cl_of_mem (K := K.toSubgroup) haK, this]

theorem Onto.mono (h : Onto K A T Q) (hQ : Q ⊆ Q') : Onto K A T Q' := fun _ v hv hi f => by
  obtain ⟨F, h1, h2, h3⟩ := h v hv hi f
  exact ⟨F, h1, h2, fun w hw => h3 w fun h => hw (h.imp_right (hQ ·))⟩

theorem Onto.exists_char (h : Onto K A T Q) {ι : Type} (v : ι → Place p) (hT : ∀ i, v i ∈ T)
    (hinj : ∀ i j, ∀ g ∈ K, g • v i = v j → i = j) (f : ∀ i, ↥((v i).D ⊓ K) →ₜ* Multiplicative A) :
    ∃ F : K.toSubgroup →ₜ* Multiplicative A,
      (∀ i (x : K.toSubgroup) (hx : ↑x ∈ (v i).D), F x = f i ⟨x, hx, x.2⟩) ∧
      (∀ w ∈ T, (∀ i, w ∉ (v i).prime K) → ∀ x : K.toSubgroup, ↑x ∈ w.D → F x = 1) ∧
      ∀ w ∉ Q, (∀ i, w ∉ (v i).prime K) → ∀ x : K.toSubgroup, ↑x ∈ w.I → F x = 1 := by
  obtain ⟨F, h1, h2, h3⟩ := h v hT hinj f
  refine ⟨F, h1, h2, fun w hw hi x hx => ?_⟩
  by_cases hwT : w ∈ T
  exacts [h2 w hwT hi x (w.I_le_D hx), h3 w (not_or_intro hwT hw) x hx]

theorem Onto.anti (h : Onto K A T Q) (hS : IsStable K S) (hST : S ⊆ T) : Onto K A S Q := by
  intro _ v hv hi f
  obtain ⟨F, h1, h2, h3⟩ := h.exists_char v (fun i => hST (hv i)) hi f
  exact ⟨F, h1, fun w hw => h2 w (hST hw), fun w hw => h3 w (fun h => hw (.inr h))
    fun i ⟨g, hg, e⟩ => hw (.inl (e ▸ hS g hg _ (hv i)))⟩

theorem toZModPow_eq_zero {n : ℕ} {x : ℤ_[p]} : PadicInt.toZModPow n x = 0 ↔ (p : ℤ_[p]) ^ n ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

theorem toZModPow_eq_iff {n : ℕ} {x y : ℤ_[p]} :
    PadicInt.toZModPow n x = PadicInt.toZModPow n y ↔ dist x y ≤ (p : ℝ) ^ (-n : ℤ) := by
  rw [← RingHom.sub_mem_ker_iff, PadicInt.ker_toZModPow, dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow]

theorem continuous_red (n : ℕ) : Continuous (PadicInt.toZModPow (p := p) n) :=
  ((IsLocallyConstant.iff_eventually_eq _).2 fun x => Filter.mem_of_superset
    (Metric.closedBall_mem_nhds x (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) (-n : ℤ)))
    fun _ h => toZModPow_eq_iff.2 h).continuous

def mulHom {B : Type} [AddCommGroup B] [TopologicalSpace B] (f : A →+ B) (hf : Continuous f) :
    Multiplicative A →ₜ* Multiplicative B := ⟨f.toMultiplicative, hf⟩

variable (p) in
noncomputable def red (n : ℕ) : Multiplicative ℤ_[p] →ₜ* Multiplicative (ZMod (p ^ n)) :=
  mulHom (PadicInt.toZModPow n).toAddMonoidHom (continuous_red n)

theorem exists_cl (f : K.toSubgroup →ₜ* Multiplicative ℤ_[p])
    (hf : ∀ w ∉ S, ∀ x : K.toSubgroup, ↑x ∈ w.I → f x = 1) :
    ∃ F : Cl K S →ₜ* Multiplicative ℤ_[p], ∀ x (hx : x ∈ K.toSubgroup), F (cl K S x) = f ⟨x, hx⟩ := by
  obtain ⟨F, hF⟩ := Cl.exists_lift (fun a ha => by
    obtain ⟨n, hn⟩ := not_forall.1 (mt (PadicInt.ext_of_toZModPow (x := a.toAdd) (y := 0)).1 ha)
    rw [map_zero] at hn
    refine ⟨⟨(red p n).toMonoidHom.ker, (isOpen_discrete {1}).preimage (red p n).continuous⟩, hn, n,
      fun b => ?_⟩
    exact (toZModPow_eq_zero (x := (b ^ p ^ n).toAdd)).2 (by simp)) f hf
  exact ⟨F, fun x hx => by rw [cl_of_mem hx, hF]⟩

theorem exists_pi {G J : Type} [Group G] [TopologicalSpace G] (F : J → G →ₜ* Multiplicative A) :
    ∃ E : G →ₜ* Multiplicative (J → A), ∀ g (a : J → A), (∀ j, F j g = .ofAdd (a j)) → E g = .ofAdd a :=
  ⟨⟨MonoidHom.mk' (fun g => .ofAdd fun j => (F j g).toAdd) fun a b => funext fun j => map_mul (F j) a b,
    continuous_pi fun j => (F j).continuous⟩, fun _ _ h => funext h⟩

theorem unram_of_mem_prime (F : K.toSubgroup →ₜ* Multiplicative A) {v w : Place p} (hw : w ∈ v.prime K)
    (h : ∀ x : K.toSubgroup, ↑x ∈ v.I → F x = 1) (x : K.toSubgroup) (hx : ↑x ∈ w.I) : F x = 1 := by
  obtain ⟨g, hg, rfl⟩ := hw
  simpa only [map_mul, map_inv, inv_mul_cancel_comm] using
    h (⟨g, hg⟩⁻¹ * x * ⟨g, hg⟩) (Place.mem_I_smul.1 hx)

theorem Onto.exists_cl (h : Onto K ℤ_[p] T Q) {ι : Type} (v : ι → Place p) (hT : ∀ i, v i ∈ T)
    (hinj : ∀ i j, ∀ g ∈ K, g • v i = v j → i = j) (f : ∀ i, ↥((v i).D ⊓ K) →ₜ* Multiplicative ℤ_[p])
    (hQS : Q ⊆ S) (hf : ∀ i, (v i).prime K ⊆ S ∨ ∀ x : ↥((v i).D ⊓ K), ↑x ∈ (v i).I → f i x = 1) :
    ∃ F : Cl K S →ₜ* Multiplicative ℤ_[p], ∀ i x (hx : x ∈ (v i).D ⊓ K), F (cl K S x) = f i ⟨x, hx⟩ := by
  obtain ⟨F, h1, -, h3⟩ := h.exists_char v hT hinj f
  obtain ⟨E, hE⟩ := Aux.exists_cl (S := S) F fun w hw => by
    by_cases hi : ∃ i, w ∈ (v i).prime K
    · obtain ⟨i, hi⟩ := hi
      exact unram_of_mem_prime F hi fun x hx =>
        (h1 i x (Place.I_le_D _ hx)).trans ((hf i).resolve_left (fun h => hw (h hi)) _ hx)
    · exact h3 w (fun h => hw (hQS h)) (not_exists.1 hi)
  exact ⟨E, fun i x hx => (hE x hx.2).trans (h1 i _ hx.1)⟩

theorem Onto.free (h : Onto K ℤ_[p] T Q) {ι : Type} [DecidableEq ι] (q : ι → Marked p)
    (hq : ∀ i, (q i).IsDeep K) (hT : ∀ i, (q i).w ∈ T)
    (hinj : ∀ i j, ∀ g ∈ K, g • (q i).w = (q j).w → i = j)
    (hS : IsStable K S) (hQS : Q ⊆ S) (hqS : ∀ i, (q i).w ∈ S) :
    ∃ F : Cl K S →ₜ* Multiplicative (ι ⊕ ι → ℤ_[p]), ∀ i,
      F (cl K S (q i).τ) = .ofAdd (Pi.single (.inl i) 1) ∧
      F (cl K S (q i).φ) = .ofAdd (Pi.single (.inr i) 1) := by
  choose f hτ hφ _ using fun i => (hq i).exists_coords
  let l (a b : ℤ_[p]) := mulHom ((AddMonoidHom.mulLeft a).coprod (AddMonoidHom.mulLeft b))
    (show Continuous fun x : ℤ_[p] × ℤ_[p] => a * x.1 + b * x.2 by fun_prop)
  have hl (a b x y) : l a b (.ofAdd (x, y)) = .ofAdd (a * x + b * y) := rfl
  let δ (s : ι ⊕ ι) : ι ⊕ ι → ℤ_[p] := Pi.single s 1
  choose F hF using fun s => h.exists_cl (fun i => (q i).w) hT hinj
    (fun i => (l (δ (.inl i) s) (δ (.inr i) s)).comp (f i)) hQS
    fun i => .inl fun _ ⟨g, hg, e⟩ => e ▸ hS g hg _ (hqS i)
  obtain ⟨E, hE⟩ := exists_pi F
  refine ⟨E, fun i => ⟨hE _ _ fun s => ?_, hE _ _ fun s => ?_⟩⟩
  · rw [hF s i _ ⟨Place.I_le_D _ (hq i).isTau.1.1, (hq i).isTau.1.2⟩, ContinuousMonoidHom.comp_toFun,
      hτ i _ rfl, hl]
    simp [δ]
  · rw [hF s i _ ⟨(hq i).isFrob.mem_D, (hq i).isFrob.mem⟩, ContinuousMonoidHom.comp_toFun, hφ i _ rfl, hl]
    simp [δ]

theorem Onto.frob_basis (h : Onto K ℤ_[p] T Q) {ι : Type} [DecidableEq ι] (v : ι → Place p)
    (φ : ι → 𝔾 p) (hφ : ∀ i, (v i).IsFrob K (φ i)) (hT : ∀ i, v i ∈ T)
    (hinj : ∀ i j, ∀ g ∈ K, g • v i = v j → i = j) (hQS : Q ⊆ S) :
    ∃ F : Cl K S →ₜ* Multiplicative (ι → ℤ_[p]), ∀ i, F (cl K S (φ i)) = .ofAdd (Pi.single i 1) := by
  choose f hI hf using fun i => (v i).exists_unramChar K
  choose F hF using fun j => h.exists_cl v hT hinj (fun i => if j = i then f i else 1) hQS
    fun i => .inr fun x hx => by split_ifs; exacts [hI i x hx, rfl]
  obtain ⟨E, hE⟩ := exists_pi F
  refine ⟨E, fun i => hE _ _ fun j => ?_⟩
  rw [hF j i _ ⟨(hφ i).mem_D, (hφ i).mem⟩, Pi.single_apply]
  split_ifs
  exacts [hf i _ (hφ i), rfl]

theorem Onto.of_reps (hT : IsPrimeSet K T)
    (h : ∀ (ι : Type) [Finite ι] (v : ι → Place p), IsReps K T v →
      ∀ f : ∀ i, ↥((v i).D ⊓ K) →ₜ* Multiplicative A, ∃ F : K.toSubgroup →ₜ* Multiplicative A,
      (∀ i (x : K.toSubgroup) (hx : ↑x ∈ (v i).D), F x = f i ⟨x, hx, x.2⟩) ∧
      ∀ w ∉ T ∪ Q, ∀ x : K.toSubgroup, ↑x ∈ w.I → F x = 1) : Onto K A T Q := by
  intro ι v hv hi f
  have : Finite ι := by
    obtain ⟨n, u, hu⟩ := hT.exists_reps
    choose k g hg e using fun i => hu.surj _ (hv i)
    refine .of_injective k fun i j hij => hi i j (g j * (g i)⁻¹) (mul_mem (hg j) (inv_mem (hg i))) ?_
    rw [← e i, ← e j, hij, mul_smul, inv_smul_smul]
  obtain ⟨n, u, hu⟩ := (hT.diff (isPrimeSet_primesOf K.toSubgroup
    ((Set.finite_range v).image _)).stable).exists_reps
  have hs (w) (hw : w ∈ T) (h : ∀ i, w ∉ (v i).prime K) :=
    hu.surj w ⟨hw, by rintro ⟨_, ⟨i, rfl⟩, e⟩; exact h i e⟩
  obtain ⟨F, h1, h2⟩ := h _ (Sum.elim v u) ⟨Sum.rec hv fun j => (hu.mem j).1, fun w hw => by
      by_contra hc
      obtain ⟨j, e⟩ := hs w hw fun i e => hc ⟨.inl i, e⟩
      exact hc ⟨.inr j, e⟩, by
      rintro (i | i) (j | j) g hg e
      · rw [hi i j g hg e]
      · exact ((hu.mem j).2 ⟨_, ⟨i, rfl⟩, g, hg, e⟩).elim
      · exact ((hu.mem i).2 ⟨_, ⟨j, rfl⟩, g⁻¹, inv_mem hg, inv_smul_eq_iff.2 e.symm⟩).elim
      · rw [hu.inj i j g hg e]⟩ (Sum.rec f fun _ => 1)
  refine ⟨F, fun i => h1 (.inl i), fun w hw hn x hx => ?_, h2⟩
  obtain ⟨j, g, hg, rfl⟩ := hs w hw hn
  have : F (⟨g, hg⟩⁻¹ * x * ⟨g, hg⟩) = 1 := h1 (.inr j) (⟨g, hg⟩⁻¹ * x * ⟨g, hg⟩) (by exact Place.mem_D_smul.1 hx)
  simpa only [map_mul, map_inv, inv_mul_cancel_comm] using this

end ArtinSoluble.Aux
