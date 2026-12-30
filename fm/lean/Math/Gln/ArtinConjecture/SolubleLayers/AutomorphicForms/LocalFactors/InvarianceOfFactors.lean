import Gln.ArtinConjecture.GaloisFields.LFunctions.CriticalFunctionalEquation.LocalFactorsIndependent
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.TwistParameter
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TateFactors.Gamma
noncomputable section
namespace ArtinSoluble.X.D10.FactorInvariance
open Z Form FC Filter ArtinGalois.ZZ
open LocalCorrespondence (WD lf IsLocalLanglandsData LF)
open LocalCorrespondence.LF (deg nrm)
variable {x y : LF} {n : ℕ} {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K']

theorem exists_cpow {q : ℕ} (h : 1 < q) {t : ℂ} (t0 : t ≠ 0) : ∃ s : ℂ, (q : ℂ) ^ (-s) = t := ⟨-(t.log / Complex.log q), by
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.2 h.ne_bot), neg_neg, mul_div_cancel₀, Complex.exp_log t0]
  rw [← Complex.natCast_log]; exact Complex.ofReal_ne_zero.2 (Real.log_pos (Nat.one_lt_cast.2 h)).ne'⟩

theorem exists_dual (V : WD x n) : ∃ U, V.IsDual U :=
  ⟨WeilDeligneDictionary.WeilDeligneDualParameter.dualWeilDeligne V, (WeilDeligneDictionary.Fin1.pDual x (LocalCorrespondence.Fin0.modelNonempty_holds x).some n _ _).2 (WeilDeligneDictionary.WeilDeligneDualParameter.par_dualWD_eq_dualP _ _)⟩

theorem dual_unique {V V' U U' : WD x n} (i : V.Iso V') (h : V.IsDual U) (k : V'.IsDual U') : U.Iso U' := by
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  rw [WeilDeligneDictionary.Fin1.pDual x M] at h k
  rw [(WeilDeligneDictionary.pIso x M n).1] at i ⊢
  rw [h, k, i]

theorem unr_iff {V : WD x n} : V.Unr ↔ V.N = 0 ∧ ∀ w, deg w = 0 → V.ρ w = 1 := and_congr_right'
  ⟨fun h w d => Matrix.ext_iff_mulVec.2 fun y => (mem_inv.1 (h.ge trivial) w d).trans (Matrix.one_mulVec y).symm,
    fun h => eq_top_iff.2 fun y _ => mem_inv.2 fun w d => by rw [h w d, Matrix.one_mulVec]⟩

theorem unr_iso {V U : WD x n} : V.Iso U → V.Unr → U.Unr := by
  rw [unr_iff, unr_iff]
  exact fun ⟨X, a, b⟩ ⟨c, d⟩ => ⟨X.mul_left_eq_zero.1 (by rw [a, c, mul_zero]), fun w e => X.isUnit.mul_eq_right.1 (by rw [b, d w e, mul_one])⟩

theorem std {K : IntermediateField ℚ Qb} [NumberField K] (w : RamanujanSelberg.Pl K) : IsStdPsi w (WeilDeligneTheory.psi (WeilDeligneTheory.ptV K w)) :=
  (C.Zeta.TateFactors.isStdPsi_iff (x := WeilDeligneTheory.ptV K w)).2 rfl

theorem exists_measureData_of_isStdPsi {w : RamanujanSelberg.Pl K} {ψ} (h : IsStdPsi w ψ) : ∃ D : LocalCorrespondence.Ms (lf w), D.ψ = ψ := (llc.2.1.1 _).2.1 ψ h.1 (ArtinGaloisProofs.CriticalFormFunctionalEquation₂.stdPsi_ne h)

structure Dat where
  q : ℕ
  (L L' e : ℂ → ℂ)
  unr : Prop

variable (ε) in
def Fac {w : RamanujanSelberg.Pl K} (V : WD (lf w) n) (d : Dat) : Prop := ∃ U U' Φ ψ, V.Iso U ∧ U.IsDual U' ∧ deg Φ = -1 ∧ IsStdPsi w ψ ∧
  d = ⟨(lf w).q, U.WeilDeligneLFactorInv Φ, U'.WeilDeligneLFactorInv Φ, U.eps ε Φ ψ, U.Unr⟩

structure Spec (π : Form) (w : RamanujanSelberg.Pl π.K) (d : Dat) : Prop where
  q : 1 < d.q
  euler : ∀ s : ℂ, (π.euler w).eval ((d.q : ℂ) ^ (-s)) = d.L (s + π.x)
  eps : ∀ s, epsF π w s = d.e (s + π.x)
  gamma : ∀ s, π.gamma w s = d.e (s + π.x) * d.L (s + π.x) / d.L' (1 - (s + π.x))
  unr : (∃ V, π.IsPar w V ∧ V.Unr) ↔ d.unr

theorem Spec.euler_eq {π π' : Form} {w w' d} (h : Spec π w d) (k : Spec π' w' d) (e : π.x = π'.x) : π.euler w = π'.euler w' :=
  Polynomial.eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : ℂ)).infinite_compl.mono fun t n => by
    obtain ⟨s, rfl⟩ := exists_cpow h.q n
    exact (h.euler s).trans (e ▸ (k.euler s).symm))

theorem spec (L : IsLocalLanglandsData a ε r) {π : Form} {w V V' Φ ψ} (h : π.IsPar w V) (du : V.IsDual V') (d : deg Φ = -1) (st : IsStdPsi w ψ) :
    Spec π w ⟨(lf w).q, V.WeilDeligneLFactorInv Φ, V'.WeilDeligneLFactorInv Φ, V.eps ε Φ ψ, V.Unr⟩ := by
  have key {P : (ℂ → ℂ) → Prop} {f : ℂ → ℂ} (h : P f) (k : ∀ g, P g → ∀ s, g s = f s) : ∀ s, Classical.epsilon P s = f s := k _ (Classical.epsilon_spec ⟨f, h⟩)
  refine ⟨one_lt_q _, h.euler_spec d, key ?_ ?_, key ?_ ?_, fun ⟨U, k, u⟩ => unr_iso (k.unique h) u, fun u => ⟨V, h, u⟩⟩
  · exact ⟨a, ε, r, V, Φ, ψ, L, h, d, st, fun _ => rfl⟩
  · exact fun g ⟨_, _, _, U, _, _, L', k, d', st', e⟩ s => (e s).trans (ArtinGaloisProofs.CriticalFormFunctionalEquation₂.eps_std llc L L' (k.unique h) d' d st' st _)
  · exact ⟨a, ε, r, V, V', Φ, ψ, L, h, du, d, st, fun _ => rfl⟩
  intro g ⟨_, _, _, U, U', _, _, L', k, du', d', st', e⟩ s
  rw [e, ArtinGaloisProofs.CriticalFormFunctionalEquation₂.eps_std llc L L' (k.unique h) d' d st' st, ArtinGaloisProofs.CriticalFormFunctionalEquation₂.inverse_LFactor_eq_of_iso_of_deg (k.unique h) d' d, ArtinGaloisProofs.CriticalFormFunctionalEquation₂.inverse_LFactor_eq_of_iso_of_deg (dual_unique (k.unique h) du' du) d' d]

theorem Fac.spec (L : IsLocalLanglandsData a ε r) {π : Form} {P w d} (hP : π.IsCusp P) (h : Fac ε (r _ _ (TwistParameter.irr P w)) d) : Spec π w d := by
  obtain ⟨U, U', Φ, ψ, i, du, d, st, rfl⟩ := h
  exact FactorInvariance.spec L ((TwistParameter.par_iff L hP).2 i) du d st

theorem exists_gal {F E A B : Type} [Field F] [Field E] [Field A] [Field B] [Algebra F A] [Algebra E B] [Algebra.IsIntegral E B] (c : F ≃+* E) (b : A ≃+* B)
    (e : ∀ a, b (algebraMap _ _ a) = algebraMap _ _ (c a)) : ∃ θ : (B ≃ₐ[E] B) →* (A ≃ₐ[F] A), Continuous θ ∧ Function.Surjective θ ∧ ∀ g z, b (θ g z) = g (b z) := by
  let θ : (B ≃ₐ[E] B) →* (A ≃ₐ[F] A) := .mk' (fun g => .ofRingEquiv (f := b.trans (g.toRingEquiv.trans b.symm)) fun a => b.injective (by simp [e]))
    fun _ _ => by ext; simp
  have k (g z) : b (θ g z) = g (b z) := b.apply_symm_apply _
  refine ⟨θ, continuous_of_continuousAt_one θ fun s h => ?_, fun g =>
    ⟨.ofRingEquiv (f := b.symm.trans (g.toRingEquiv.trans b)) (c.surjective.forall.2 fun a => by simp [← e]), by ext; simp [θ]⟩, k⟩
  obtain ⟨M, _, h⟩ := (krullTopology_mem_nhds_one_iff F A s).1 (θ.map_one ▸ h)
  let v := Module.finBasis F M
  refine (eventually_all.2 fun i => (stabilizer_isOpen_of_isIntegral (K := E) (b (v i))).eventually_mem (one_mem _)).mono fun g m => h fun z => ?_
  exact LinearMap.congr_fun (v.ext (f₁ := (θ g).toLinearMap ∘ₗ M.val.toLinearMap) (f₂ := M.val.toLinearMap) fun i => b.injective ((k _ _).trans (m i))) z

theorem exists_weil (c : x.K ≃+* y.K) (cont : Continuous c) (q : x.q = y.q) : ∃ (e : LocalCorrespondence.Ext x y) (θ : y.W →* x.W), e.f = c.toRingHom ∧ e.deg = 1 ∧
    Continuous θ ∧ Function.Surjective θ ∧ (∀ w, deg (θ w) = deg w) ∧ ∀ w, e.Im w (θ w) := by
  obtain ⟨b, e⟩ : ∃ b : x.Kb ≃+* y.Kb, ∀ a, b (algebraMap _ _ a) = algebraMap _ _ (c a) := ⟨_, IsAlgClosure.equivOfEquiv_algebraMap x.Kb y.Kb c⟩
  obtain ⟨θ, ct, sur, k⟩ := exists_gal c b e
  have W : y.W.map (θ.prodMap (.id _)) = x.W := by
    refine (MonoidHom.map_closure ..).trans (congrArg _ (.trans (congrArg _ (Set.ext fun w => ?_)) (Set.image_preimage_eq _ (sur.prodMap Function.surjective_id))))
    refine and_congr_right' (b.surjective.forall.trans (forall₃_congr fun ζ m _ => ?_))
    rw [← q, ← k, ← map_pow, ← map_pow, b.injective.eq_iff, b.injective.eq_iff]; rfl
  have one {F E : Type} [Field F] [Field E] (c : F ≃+* E) : (letI := c.toRingHom.toAlgebra; Module.finrank F E) = 1 :=
    letI := c.toRingHom.toAlgebra; Algebra.finrank_eq_one_iff_bijective_algebraMap.2 c.bijective
  exact ⟨⟨c.toRingHom, cont, b, e⟩, ((θ.prodMap (.id _)).comp y.W.subtype).codRestrict _ fun w => W.le ⟨w, w.2, rfl⟩, rfl, one c,
    ((ct.prodMap continuous_id).comp continuous_subtype_val).subtype_mk _, fun w => let ⟨u, m, e⟩ := W.ge w.2; ⟨⟨u, m⟩, Subtype.ext e⟩, fun _ => rfl, fun _ => k _⟩

theorem local_equiv (L : IsLocalLanglandsData a ε r) (c : x.K ≃+* y.K) (cont : Continuous c) (q : x.q = y.q) (D : LocalCorrespondence.Ms x) (D' : LocalCorrespondence.Ms y) (hψ : ∀ b, D.ψ b = D'.ψ (c b))
    (σ : LocalCorrespondence.Irr x n) (τ : LocalCorrespondence.Irr y n) (j : σ.V ≃ₗ[ℂ] τ.V) (hj : ∀ g b, j (σ.π g b) = τ.π (Matrix.GeneralLinearGroup.map c.toRingHom g) (j b)) :
    ∃ V' Φ U U' Φ', (r x n σ).IsDual V' ∧ deg Φ = -1 ∧ (r y n τ).Iso U ∧ U.IsDual U' ∧ deg Φ' = -1 ∧
      Dat.mk x.q ((r x n σ).WeilDeligneLFactorInv Φ) (V'.WeilDeligneLFactorInv Φ) ((r x n σ).eps ε Φ D.ψ) (r x n σ).Unr = ⟨y.q, U.WeilDeligneLFactorInv Φ', U'.WeilDeligneLFactorInv Φ', U.eps ε Φ' D'.ψ, U.Unr⟩ := by
  obtain ⟨e, θ, f, one, ct, sur, dg, im⟩ := exists_weil c cont q
  obtain ⟨nε, nr⟩ := ((llc.2.2.2.2.2.2 a ε r L).2 x y e).2 one
  rw [f] at nε nr
  obtain ⟨X, hN, hX⟩ := nr n σ τ j hj
  have nm (s w) : nrm s (θ w) = nrm s w := by rw [nrm, nrm, dg, q]
  obtain ⟨P, pN, pρ⟩ : ∃ P : WD x n → WD y n, (∀ V, (P V).N = V.N) ∧ ∀ V w, (P V).ρ w = V.ρ (θ w) :=
    ⟨fun V => ⟨V.ρ.comp θ, V.N, V.smooth.preimage ct, V.nil, fun w => by rw [← nm]; exact V.rel _, fun _ => V.ss _⟩, fun _ => rfl, fun _ _ => rfl⟩
  have inv (V) : (P V).inv = V.inv := by rw [WD.inv, WD.inv, ← sur.iInf_comp]; simp only [pρ, dg]
  generalize r x n σ = V at hN hX
  have ep (s) : ε x D.ψ (V.tr * nrm s) = ε y D'.ψ ((P V).tr * nrm s) := by
    rw [← ArtinGaloisProofs.e_l1c.tw_tr, nε D D' n _ (P (ArtinGaloisProofs.e_l1c.tw V s)) hψ ⟨1, by simp [pN], fun w u h => by simp [pρ, (llc.2.1.2.1 x y e w).unique h (im w)]⟩]
    exact congrArg _ (funext fun w => by simpa only [WD.tr, Pi.mul_apply, pρ, nm] using congrFun (ArtinGaloisProofs.e_l1c.tw_tr V s) (θ w))
  obtain ⟨V', du⟩ := exists_dual V
  obtain ⟨Φ, d⟩ := FC.exists_frob y
  refine ⟨V', θ Φ, P V, P V', Φ, du, (dg Φ).trans d, iso_symm ⟨X, by rwa [pN], fun w => by rw [pρ, hX _ _ (im w)]⟩,
    du.imp fun B h => ⟨by rw [pN, pN, h.1], fun w => by rw [pρ, pρ, h.2]⟩, d, ?_⟩
  unfold WD.WeilDeligneLFactorInv WD.eps WD.Unr WD.inertiaInvariantsKerMonodromy
  simp only [inv, pN, pρ, q, ep]

theorem fac_equiv (L : IsLocalLanglandsData a ε r) {f : K ≃+* K'} {v : RamanujanSelberg.Pl K} {w : RamanujanSelberg.Pl K'} (o : AutomorphicRepresentationsGL.Over f v w) (c : (lf v).K ≃+* (lf w).K) (cont : Continuous c)
    (ec : ∀ b, c (algebraMap K _ b) = algebraMap K' _ (f b)) {ψ} (st : IsStdPsi w ψ) (σ : LocalCorrespondence.Irr (lf v) n) (τ : LocalCorrespondence.Irr (lf w) n) (j : σ.V ≃ₗ[ℂ] τ.V)
    (hj : ∀ g b, j (σ.π g b) = τ.π (Matrix.GeneralLinearGroup.map c.toRingHom g) (j b)) : ∃ d, Fac ε (r _ n σ) d ∧ Fac ε (r _ n τ) d := by
  obtain ⟨D', rfl⟩ := exists_measureData_of_isStdPsi st
  have st' : IsStdPsi v (D'.ψ.compAddMonoidHom c.toAddMonoidHom) := ⟨st.1.comp cont, fun b h => by
    rw [← Algebra.trace_eq_of_algEquiv f.toRatAlgEquiv]
    exact (congrArg D'.ψ (ec b)).trans (st.2 _ fun u n => ((AutomorphicRepresentationsGL.over_placeTransport f u).val b).trans_le (h _ fun e => n ((AutomorphicRepresentationsGL.plE f).injective (e.trans o.eq))))⟩
  obtain ⟨D, e⟩ := exists_measureData_of_isStdPsi st'
  obtain ⟨V', Φ, U, U', Φ', du, d, i, du', d', k⟩ := local_equiv L c cont (Nat.cast_injective (R := ℝ) o.residue_card_eq_of_over.symm) D D' (DFunLike.congr_fun e) σ τ j hj
  exact ⟨_, ⟨_, V', Φ, D.ψ, iso_refl _, du, d, e ▸ st', rfl⟩, U, U', Φ', _, i, du', d', st, k⟩

end ArtinSoluble.X.D10.FactorInvariance
