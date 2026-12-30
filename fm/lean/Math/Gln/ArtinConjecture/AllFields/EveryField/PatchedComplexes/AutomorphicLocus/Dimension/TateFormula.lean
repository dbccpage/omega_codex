import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.Dimension.LocalConditions
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.Dimension.TangentVectors
noncomputable section
namespace ArtinAllFields.EF.Sh.AutomorphicLocus.LocusDimension
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function Module RankInduction₂ RankInduction₂.InnerPoints TrivSqZeroExt
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O A k : Type} [CommRing O] [IsScal p O] [CommRing A] [IsCNL A] [Field k] [Algebra A k]

abbrev TamePrime₂ (S : F.Lev) : Type := {v : S.primes // ¬ Wild v.1}

theorem sum_deg [Fintype (WildPrime F)] : ∑ v : WildPrime F, v.1.place.locDeg F.G = 2 * F.d := by
  rw [← Finset.sum_subtype (wildLev F).primes (fun _ => mem_wildLev) fun v => v.place.locDeg F.G, ← Finset.sum_fiberwise _ up]
  simp only [sum_locDeg]; simp

theorem exists_indep {V ι κ : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Fintype ι] [Fintype κ] {m a : ℕ} {b : ι → ℕ} {c : κ → ℕ}
    (f : V →ₗ[k] Fin a → k) (g : ∀ i, V →ₗ[k] Fin (b i) → k) (h : ∀ i, V →ₗ[k] Fin (c i) → k) (le : m + a + ∑ i, b i + ∑ i, c i ≤ finrank k V) :
    ∃ z : Fin m → V, LinearIndependent k z ∧ ∀ a, f (z a) = 0 ∧ (∀ i, g i (z a) = 0) ∧ ∀ i, h i (z a) = 0 := by
  let Φ := f.prod (.prod (.pi g) (.pi h))
  have := Gal.Det.finrank_le_ker Φ ⊤ fun _ => trivial
  simp [finrank_pi_fintype] at this
  obtain ⟨z, ind⟩ := exists_linearIndependent_of_le_finrank (show m ≤ finrank k Φ.ker by omega)
  exact ⟨_, ind.map' Φ.ker.subtype Φ.ker.ker_subtype, fun a => have e : Φ (z a) = 0 := (z a).2
    ⟨congrArg (·.1) e, fun i => congrArg (·.2.1 i) e, fun i => congrArg (·.2.2 i) e⟩⟩

attribute [-simp] Matrix.coe_units_inv
theorem exists_frame (J : (Mat n k)ˣ) (x : Mat n k) : ∃ U : (Mat n (DualNumber k))ˣ, fs U.1 = J ∧ ∀ s a, J⁻¹.1 * fs a * J.1 ∈ tri n k s →
    J⁻¹.1 * sn a * J.1 - (x * (J⁻¹.1 * fs a * J.1) - J⁻¹.1 * fs a * J.1 * x) ∈ tri n k s → U⁻¹.1 * a * U.1 ∈ tri n _ s := by
  refine ⟨⟨du J (J * x), du J⁻¹.1 (-x * J⁻¹.1), dualNumber_matrix_ext (by simp) (by simp [dualNumberSndMatrix_mul, dualNumberSndMatrix_one, mul_assoc]), dualNumber_matrix_ext (by simp) (by simp [dualNumberSndMatrix_mul, dualNumberSndMatrix_one, mul_assoc])⟩, fst_dualMatrix .., fun s a f g => ?_⟩
  have {a} (f : fs a ∈ tri n k s) (g : sn a ∈ tri n k s) : a ∈ tri n _ s := fun i l o => TrivSqZeroExt.ext (f i l o) (g i l o)
  refine this (by simpa) ?_
  convert g using 1; simp [dualNumberSndMatrix_mul]; noncomm_ring

section
variable (hp : (p : A) ∈ maximalIdeal A) {X : F.G →* Mat n k} {η₀ : TamePrime F → Fin (n + 1) → k} {J : WildPrime F → (Mat n k)ˣ} (h : IsMat S A X η₀ J)
include hp h
attribute [local simp] Gal.Det.X_inv Gal.Det.X_inv'

theorem exists_adj : ∃ (e e' : Mat n k ≃ₗ[k] Fin (n + 1) × Fin (n + 1) → k) (ρ : MatRep F.G _ k), ρ.IsRep A S.set ∧ (∀ g b, ρ.lin g (e b) = e (X g * b * X g⁻¹)) ∧
    ∀ g b, (ρ.tate A).lin g (e' b) = e' ((epsChar F.G A k g).1 • (X g * b * X g⁻¹)) := by
  obtain ⟨e, e', tr⟩ : ∃ e e' : Mat n k ≃ₗ[k] Fin (n + 1) × Fin (n + 1) → k, ∀ a b, e a ⬝ᵥ e' b = (a * b).trace :=
    let e : Mat n k ≃ₗ[k] _ := ((LinearEquiv.curry k k _ _).trans (Matrix.ofLinearEquiv k)).symm
    ⟨e, (Matrix.transposeLinearEquiv _ _ k k).trans e, fun _ _ => Fintype.sum_prod_type _⟩
  obtain ⟨π, hπ⟩ : ∃ π : F.G →* End k (Fin (n + 1) × Fin (n + 1) → k), ∀ g v, π g v = e (X g * e.symm v * X g⁻¹) :=
    ⟨⟨⟨fun g => e.toLinearMap ∘ₗ .mulLeftRight k (X g, X g⁻¹) ∘ₗ e.symm.toLinearMap, LinearMap.ext (by simp)⟩, fun g h => LinearMap.ext (by simp [mul_assoc])⟩, fun _ _ => rfl⟩
  refine ⟨e, e', ⟨⟨fun g => (π g).toMatrix', by simp⟩, by simp [LinearMap.toMatrix'_mul]⟩, ⟨hp, fun i j => ?_, fun g m => ?_⟩,
    (and_iff_left_of_imp fun act g b => ?_).2 (by simp [hπ])⟩
  · exact ((((h.cont.mul (.const (e.symm (Pi.single j 1)))).mul (h.cont.comp continuous_inv)).map (e.toLinearMap.restrictScalars A)).apply i).congr (by simp [hπ])
  · have : X g⁻¹ = 1 := by rw [← (Gal.Det.X_inv (X := X) g).1, h.unr g m, one_mul]
    simp [show π g = 1 from LinearMap.ext (by simp [hπ, this, h.unr g m])]
  refine dotProduct_eq _ _ (e.surjective.forall.2 fun a => ?_)
  rw [dotProduct_comm _ (e a), dotProduct_comm _ (e a), MatRep.lin_apply, MatRep.tate_apply, Matrix.smul_mulVec, map_smul, dotProduct_smul, dotProduct_smul,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, ← MatRep.lin_apply, act, tr, tr, mul_assoc, mul_assoc, Matrix.trace_mul_comm]
  simp only [inv_inv, mul_assoc]

variable (dp : ∀ v : TamePrime₂ S, Deep v.1.1) (sp : Submodule.span k (.range fun g : F.ε.ker => X g) = ⊤) (ne₁ : ∃ g, (epsChar F.G A k g).1 ≠ 1)
include dp sp ne₁

theorem global : ∃ (V : Type) (_ : AddCommGroup V) (_ : Module k V) (_ : FiniteDimensional k V) (H : V →ₗ[k] F.G → Mat n k), (∀ x, H x = 0 → x = 0) ∧
    (∀ x, Gal.Det.IsTan A S X (H x)) ∧
    (n + 1) * (n + 1) + ∑ v : TamePrime₂ S, finrank k (Subalgebra.centralizer k (X '' Dec v.1.1)).toSubmodule + F.d * ((n + 1) * (n + 1)) ≤ finrank k V := by
  obtain ⟨e, e', ρ, hρ, act, act'⟩ := exists_adj hp h
  have act g v : e.symm ((ρ g).mulVec v) = X g * e.symm v * X g⁻¹ := e.injective (by rw [← act]; simp)
  refine ⟨ρ.cocycles A S.set, inferInstance, inferInstance, Selmer.finite_cocycles (Gal.Det.complex F) S.isLevel hρ,
    ⟨⟨fun z g => e.symm (z.1 g) * X g, fun _ _ => funext (by simp [add_mul])⟩, fun _ _ => funext (by simp)⟩,
    fun z o => Subtype.ext (funext fun g => by simpa [mul_assoc] using congrArg (· g * X g⁻¹) o),
    fun z => ⟨by simp [z.2.mul, act, add_mul, mul_assoc], (z.2.cont.map (e.symm.toLinearMap.restrictScalars A)).mul h.cont, fun g m => by simp [z.2.unr g m]⟩, ?_⟩
  rw [Selmer.finrank_cocycles (Gal.Det.complex F) S.isLevel hρ (isReps S), index_eq F, Nat.mul_div_cancel_left _ two_pos]
  refine add_le_add (add_le_add ?_ ?_) (by simp)
  · have hτ := hρ.tate S.isLevel.2
    have := Selmer.finite_cocycles (Gal.Det.complex F) S.isLevel hτ
    refine le_trans ?_ (Submodule.finrank_mono (hτ.range_cobd_le S.set))
    rw [LinearMap.finrank_range_of_inj]; · simp
    refine (injective_iff_map_eq_zero _).2 (e'.surjective.forall.2 fun b z => ?_)
    have key g (ne : (epsChar F.G A k g).1 ≠ 1) : (b * X g).trace = 0 := by
      have := congrArg (fun m => (m * X g).trace) (e'.injective ((act' g b).symm.trans (sub_eq_zero.1 (congrFun z g))))
      exact eq_zero_of_mul_eq_self_left ne (by simpa [mul_assoc, Matrix.trace_mul_comm (X g) b] using this)
    obtain ⟨g, ne⟩ := ne₁
    have := LinearMap.ext_on_range (f := Matrix.traceLinearMap _ k k ∘ₗ .mulLeft k (b * X g)) (g := 0) sp fun x => by
      simpa [mul_assoc] using key (g * x) (by rwa [map_mul, epsChar_eq_one (g := x.1) x.2, mul_one])
    have : b * X g = 0 := Matrix.ext_iff_trace_mul_right.2 fun x => (LinearMap.congr_fun this x).trans (by simp)
    simpa [mul_assoc] using congrArg (· * X g⁻¹) this
  rw [← Fintype.sum_subtype_add_sum_subtype fun v : S.primes => Wild v.1]
  refine le_add_left (Finset.sum_le_sum fun v _ => (e'.finrank_map_eq _).ge.trans (Submodule.finrank_mono (Submodule.map_le_iff_le_comap.2 fun b m g hg => (act' g b).trans ?_)))
  simp [m _ ⟨g, hg, rfl⟩, mul_assoc, epsChar_eq_one (g := g) (eps_deep (dp v) hg)]

theorem count (ne : ∀ χ ∈ [1, epsChar F.G A k], ∀ v : WildPrime F, Pairwise fun i l => ∃ g : Dec v.1, ((J v)⁻¹.1 * X g * (J v).1) i i ≠ χ g.1 * ((J v)⁻¹.1 * X g * (J v).1) l l) :
    ∃ (r : Fin (F.d * (n + 1) + 1 + Fintype.card (TamePrime₂ S) * (n + 1)) → F.G →* Mat n (DualNumber k)) (η : _ → TamePrime F → _),
      (∀ a, ∃ U, IsMat S A (r a) (η a) U ∧ (∀ g, fs (r a g) = X g) ∧ (∀ v i, (η a v i).fst = η₀ v i) ∧ ∀ v, fs (U v).1 = J v) ∧
      ∀ b : _ → k, (∀ g, ∑ a, b a * (r a g).trace.snd = 0) → (∀ v i, ∑ a, b a * (η a v i).snd = 0) → ∀ a, b a = 0 := by
  have := Fintype.ofFinite (WildPrime F)
  obtain ⟨V, _, _, _, H, inj, tan, dim⟩ := global hp h dp sp ne₁
  obtain ⟨m, lt, Φ₁, h₁⟩ := cost_exists_linearMap_traceless_cocycle_eq_zero X (top_unique (sp.ge.trans (Submodule.span_mono (Set.range_comp_subset_range _ X))))
  choose Φ₂ h₂ using fun v : WildPrime F => cost_exists_linearMap_cocycle_sub_ad_mem_tri hp v.2 ⟨⟨fun g => (J v)⁻¹.1 * X g * (J v).1, by simp⟩, by simp [mul_assoc]⟩
    (((IsCont.const _).mul (h.cont.comp continuous_subtype_val)).mul (.const _)) (h.flag v)
    (fun i l o => (ne 1 (by simp) v o).imp fun _ e => e.trans_eq (one_mul _)) (ne (epsChar F.G A k) (by simp) v)
  have comm (v : TamePrime₂ S) {g g'} (a : g ∈ Dec v.1.1) (b : g' ∈ Dec v.1.1) : Commute g g' := Subtype.ext (Place.IsDeep.commute (K := F.K) (dp v) ⟨a, g.2⟩ ⟨b, g'.2⟩)
  choose Φ₃ h₃ using fun v : TamePrime₂ S => cost_exists_linearMap_chart_eq_one_add_sum X (D := Dec v.1.1) (fun g m => ⟨comm v m (tau_mem v.2), comm v m (frob_mem _)⟩) (h.chart ⟨v.1.1, v.2⟩)
  obtain ⟨z, ind, ker⟩ : ∃ z : Fin (F.d * (n + 1) + 1 + Fintype.card (TamePrime₂ S) * (n + 1)) → V × (TamePrime₂ S → Fin (n + 1) → k), LinearIndependent k z ∧
      ∀ a, Φ₁ (H (z a).1) = 0 ∧ (∀ v, Φ₂ v (fun g => (J v)⁻¹.1 * H (z a).1 g * (J v).1) = 0) ∧ ∀ v, Φ₃ v (H (z a).1, (z a).2 v) = 0 := by
    let G := H ∘ₗ .fst k V (TamePrime₂ S → Fin (n + 1) → k)
    refine exists_indep (Φ₁ ∘ₗ G) (fun v => Φ₂ v ∘ₗ .pi fun g => .mulLeftRight k ((J v)⁻¹.1, (J v).1) ∘ₗ .proj g.1 ∘ₗ G) (fun v => Φ₃ v ∘ₗ H.prodMap (.proj v)) ?_
    have : (n + 1) * n = (n + 1).choose 2 * 2 := by simpa using Nat.add_one_mul_choose_eq n 1
    rw [← Finset.sum_mul, sum_deg, finrank_prod, finrank_pi_fintype, finrank_fin_fun, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    linarith only [dim, lt, congrArg (F.d * ·) this]
  have (x : V) : ∃ r : F.G →* Mat n (DualNumber k), IsCont A r ∧ (∀ g, fs (r g) = X g) ∧ ∀ g, sn (r g) = H x g :=
    ⟨⟨⟨fun g => du (X g) (H x g), dualNumber_matrix_ext (by simp) (by simpa [dualNumberSndMatrix_one] using (tan x).mul 1 1)⟩, fun _ _ => dualNumber_matrix_ext (by simp) (by simp [dualNumberSndMatrix_mul, (tan x).mul, add_comm])⟩,
      (h.cont.map (inlAlgHom A k k).toLinearMap.mapMatrix).add ((tan x).cont.map ((inrHom k k).restrictScalars A).mapMatrix), fun _ => fst_dualMatrix .., fun _ => sn_du_eq_snd ..⟩
  choose r cont fr sr using this
  refine ⟨fun a => r (z a).1, fun a v i => if m : v.1 ∈ S.primes then inl (η₀ v i) + inr ((z a).2 ⟨⟨v, m⟩, v.2⟩ i) else 0, fun a => ?_, fun b t e => ?_⟩
  · have T := tan (z a).1
    choose x hx using fun v => h₂ v (fun g => (J v)⁻¹.1 * H (z a).1 g * (J v).1) (((IsCont.const _).mul (T.cont.comp continuous_subtype_val)).mul (.const _))
      (by simp [T.mul, mul_add, add_mul, mul_assoc]) ((ker a).2.1 v)
    choose U fU hU using fun v => exists_frame (J v) (x v)
    have unr g (m : g ∈ inertiaOff F.G S.set) : r (z a).1 g = 1 := dualNumber_matrix_ext (by rw [fr, h.unr g m, map_one]) (by rw [sr, T.unr g m, dualNumberSndMatrix_one])
    refine ⟨U, ⟨cont _, unr, fun v => ?_, fun v m => funext fun _ => dif_neg m, fun v g => hU v _ _ (by rw [fr]; exact h.flag v g) (by rw [fr, sr]; exact hx v g)⟩,
      fr _, fun v i => ?_, fU⟩ <;> by_cases m : v.1 ∈ S.primes
    · exact h₃ ⟨⟨v, m⟩, v.2⟩ _ _ (fr _) (by simp only [dif_pos m]; simp) (by simp only [dif_pos m, sr, snd_add, snd_inl, snd_inr, zero_add]; exact (ker a).2.2 _)
    · simp only [dif_neg m, zero_smul, Finset.sum_const_zero, add_zero]; exact unr _ ⟨v.1.place, mt S.mem_primes.2 m, (isTau_tau v.2).1.1.1⟩
    · simp only [dif_pos m]; simp
    · simp only [dif_neg m, h.zero v m]; rfl
  refine Fintype.linearIndependent_iff.1 ind b (Prod.ext (inj _ (h₁ _ (tan _).mul (fun g => ?_) (by simp [Prod.fst_sum, (ker _).1]))) (funext₂ fun v i => ?_))
  · simpa [Prod.fst_sum, ← tl_eq_trace_snd, tangentTrace_apply, sr] using t g
  · have := e ⟨v.1.1, v.2⟩ i
    simp only [dif_pos v.1.2] at this
    simpa [Prod.snd_sum] using this
end

theorem exists_independent_tangentVectors [IsDomain A] [CharZero A] [Algebra O A] (f : 𝒰 O F n →ₐ[O] A) [IsLocalHom f] (le : Cond.all O n {} S ≤ RingHom.ker f) (dp : ∀ v : TamePrime₂ S, Deep v.1.1)
    (ne : ∃ g, F.ε g ≠ 1) (ht : ∀ j, f ((uS O F n).t j) ≠ 0) {u} (hu : f u ≠ 0)
    (sp : ∀ m : Mat n (𝒰 O F n), u • m ∈ Submodule.span (𝒰 O F n) (.range fun g : F.ε.ker => ((uS O F n).x g.1).y))
    (av₀ : (uS O F n).Avoids O 0 (RingHom.ker f)) (av₁ : (uS O F n).Avoids O 1 (RingHom.ker f)) :
    ∃ d : Fin (F.d * (n + 1) + 1 + Fintype.card (TamePrime₂ S) * (n + 1)) → _, (∀ a, d a ∈ Tan f (Cond.all O n {} S)) ∧
      ∀ b : _ → A, (∀ g, (∑ a, b a • d a) ((uS O F n).mat g).trace = 0) → (∀ v i, (∑ a, b a • d a) ((uS O F n).η v i) = 0) → ∀ a, b a = 0 := by
  obtain ⟨k, _, _, _⟩ : ∃ (k : Type) (_ : Field k) (_ : Algebra A k), IsFractionRing A k := ⟨FractionRing A, inferInstance, inferInstance, inferInstance⟩
  have inj := IsFractionRing.injective A k
  have := (FlaggedLoci.analyticLocalRing_of_isLocalHom f).loc
  have hp : (p : A) ∈ maximalIdeal A := by simpa only [map_natCast] using map_nonunit (algebraMap O A) _ IsScal.p_mem
  have s := (sols_le_ker f).1 (le_sup_left.trans le)
  have fl : ∀ a, Cond.Eqn O {} ((uS O F n).map f).toLoc a → a = 0 :=
    Ideal.span_eq_bot.1 ((Cond.map_ideal ..).symm.trans ((Ideal.map_eq_bot_iff_le_ker f).2 (le_sup_right.trans le)))
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  let φ := (algebraMap A k).comp f.toRingHom
  have zero {a} : φ a = 0 ↔ f a = 0 := map_eq_zero_iff (algebraMap A k) inj
  have l : sols O n S ≤ RingHom.ker φ := fun a m => zero.2 (le (Ideal.mem_sup_left m))
  have eq {a} (e : Cond.Eqn O {} (uS O F n).toLoc a) := zero.2 (le (Ideal.mem_sup_right e.mem))
  have mat t (g : El n _) : φ.mapMatrix (toMat t g.y) = tm (algebraMap A k) (f ∘ t) (g.map f) := congrArg (algebraMap A k).mapMatrix (map_toMat t f.toRingHom g.y)
  choose J hJ using fun v => (frame_unit (O := O) (F := F) (n := n) v).map φ.mapMatrix
  have loc (v : WildPrime F) (g : Dec v.1) : (J v)⁻¹.1 * rep l g * (J v).1 = φ.mapMatrix (toMat (uS O F n).t ((uS O F n).c v g).y) := by
    rw [mul_assoc, Units.inv_mul_eq_iff_eq_mul, hJ]; exact (rep_frame l v g).symm
  have dg (v : WildPrime F) (g : Dec v.1) i : ((J v)⁻¹.1 * rep l g * (J v).1) i i = φ ((uS O F n).δ v g i) := by
    rw [loc]; simpa [toMat_apply, sub_eq_zero] using eq (.chr v g i)
  have ep := epsChar_eq (K := F.G) (R := k) hp ((algebraMap O A).comp (padicIntHom p O))
  have M : IsMat S A (rep l) (fun v i => φ ((uS O F n).η v i)) J := ⟨(IsCont.pi fun i => .pi fun j =>
      ((IsCont.const (wt (f ∘ (uS O F n).t) i j)).mul (cont_y s.rep i j)).algebraMap k).congr fun g => (mat _ _).symm, fun g m => rep_ker l (off_pKer S m), rep_chart l,
    fun v m => funext fun i => zero.2 (congrFun (s.η_zero v m) i), fun v g i j o => by rw [loc]; simp [toMat_apply, eq (.tri v g i j o)]⟩
  obtain ⟨r, η, H, ind⟩ := count hp M dp (span_top φ (fun i j => mt zero.1 (wt_notMem (𝔭 := RingHom.ker f) ht i j)) (mt zero.1 hu) sp)
    (ne.imp fun g => mt fun e => by rwa [ep, map_eq_one_iff _ inj, map_eq_one_iff _ (StableLevel.padicInt_ringHom_injective₃ _), Units.val_eq_one] at e) (by
      simp only [dg, List.forall_mem_cons]
      refine ⟨fun v i j o => (av₀ v o).imp fun g => mt fun e => zero.1 ?_, fun v i j o => (av₁ v o).imp fun g => mt fun e => zero.1 ?_, nofun⟩ <;>
        rw [map_sub, e] <;> simp [epow, ep, φ, Fld.ε])
  have (a : _) : ∃ u ≠ 0, ∃ d ∈ Tan f (Cond.all O n {} S), (∀ g, u * algebraMap A k (d ((uS O F n).mat g).trace) = (r a g).trace.snd) ∧
      ∀ v i, u * algebraMap A k (d ((uS O F n).η v i)) = (η a v i).snd := by
    obtain ⟨U, h, e₁, e₂, e₃⟩ := H a
    obtain ⟨u, u0, Q, q, red, x, y⟩ := exists_sol hp s fl ht h (fun g => (e₁ g).trans (mat _ _)) e₂ fun v => ((e₃ v).trans (hJ v)).trans (mat _ _)
    obtain ⟨d, m, x', y'⟩ := tan_of_sol f q red
    exact ⟨u, u0, d, m, fun g => by rw [← x, x', snd_dmap_eq_mul_algebraMap], fun v i => by rw [← y, y', snd_dmap_eq_mul_algebraMap]⟩
  choose u u0 d m x y using this
  refine ⟨d, m, fun b t e a => ?_⟩
  have key {z} (e : (∑ a, b a • d a) z = 0) : ∑ a, algebraMap A k (b a) * (u a)⁻¹ * (u a * algebraMap A k (d a z)) = 0 := by
    simpa [mul_assoc, u0] using congrArg (algebraMap A k) e
  simp only [← x, ← y] at ind
  simpa [u0] using ind _ (fun g => key (t g)) (fun v i => key (e v i)) a

end ArtinAllFields.EF.Sh.AutomorphicLocus.LocusDimension
