import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Extension
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.Existence
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.CriticalModule.DominantCoefficients
noncomputable section
open scoped Classical Polynomial TensorProduct
namespace ArtinAllFields.EF.An.Find
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Function

section
variable {O O' A M M₀ ι : Type} [CommRing O] [CommRing O'] [CommRing A] [AddCommGroup M] [Module O M] [AddCommGroup M₀] [Module O M₀] [Fintype ι]

theorem exists_tensor [Algebra O A] {s : M₀ →ₗ[O] M} (o : Surjective s) {a : O} (z : algebraMap O A a = 0) (ker : ∀ f, s f = 0 → ∃ g, f = a • g) :
    ∃ β : Module.End O M →+* Module.End A (A ⊗[O] M₀), (∀ c, β (algebraMap O _ c) = algebraMap O A c • 1) ∧
      ∀ (b : Module.End O M) (b₀ : Module.End O M₀), (∀ f, s (b₀ f) = b (s f)) → b₀.baseChange A = β b := by
  obtain ⟨t, e⟩ : ∃ t : M →ₗ[O] A ⊗[O] M₀, ∀ f, t (s f) = 1 ⊗ₜ f :=
    ⟨(LinearMap.ker s).liftQ (TensorProduct.mk O A M₀ 1) (fun f h => (ker f h).elim fun g e => by
      rw [LinearMap.mem_ker, e, map_smul, ← algebraMap_smul A, z, zero_smul]) ∘ₗ (s.quotKerEquivOfSurjective o).symm.toLinearMap, by simp⟩
  have (b : Module.End O M) : ∃ β : Module.End A (A ⊗[O] M₀), ∀ v, β (t v) = t (b v) := ⟨(t ∘ₗ b ∘ₗ s).liftBaseChange A, o.forall.2 fun f => by simp [e]⟩
  choose β h using this
  have ex {f g : Module.End A (A ⊗[O] M₀)} (h : ∀ v, f (t v) = g (t v)) : f = g := by ext v; simpa [e] using h (s v)
  exact ⟨.mk' ⟨⟨β, ex (h 1)⟩, fun _ _ => ex (by simp [h])⟩ fun _ _ => ex (by simp [h]), fun c => ex fun v => (h _ v).trans (by simp),
    fun b b₀ k => ex (o.forall.2 fun f => .trans (by simp [← k, e]) (h b _).symm)⟩

theorem exists_matrix {σ : O' →+* O} {ψ : (ι → O') →ₛₗ[σ] M} (bij : Bijective ψ) (j : O' →+* A) : ∃ β : Module.End O M →+* Module.End A (ι → A),
    (∀ (b : Module.End O M) c, (∀ v, b v = σ c • v) → β b = j c • 1) ∧
      ∀ (b : Module.End O M) (m : Matrix ι ι O'), (∀ r, b (ψ r) = ψ (Matrix.vecMul r m)) → (m.map j).vecMulLinear = β b := by
  have (b : Module.End O M) : ∃ m : Matrix ι ι O', ∀ r, b (ψ r) = ψ (Matrix.vecMul r m) := by
    choose m e using fun i => bij.2 (b (ψ (Pi.single i 1)))
    exact ⟨.of m, LinearMap.congr_fun (f := b.comp ψ) (g := ψ.comp (Matrix.of m).vecMulLinear) ((Pi.basisFun O' ι).ext fun i => by simp [e])⟩
  choose γ h using this
  have un {b : Module.End O M} (m) (k : ∀ r, b (ψ r) = ψ (Matrix.vecMul r m)) : γ b = m := Matrix.ext_iff_vecMul.2 fun r => bij.1 ((h b r).symm.trans (k r))
  obtain ⟨β, e⟩ : ∃ β : Module.End O M →+* Module.End A (ι → A), ∀ b, β b = ((γ b).map j).vecMulLinear :=
    ⟨.mk' ⟨⟨fun b => ((γ b).map j).vecMulLinear, LinearMap.ext (by simp [un (b := 1) 1 (by simp)])⟩,
      fun a b => LinearMap.ext (by simp [un (b := a * b) (γ b * γ a) (by simp [h a, h b])])⟩
      fun a b => LinearMap.ext (by simp [un (b := a + b) (γ a + γ b) (by simp [h a, h b, Matrix.vecMul_add]), Matrix.map_add, Matrix.vecMul_add]), fun _ => rfl⟩
  exact ⟨β, fun b c k => LinearMap.ext (by simp [e, un (b := b) (.diagonal fun _ => c) (by simp [k])]), fun b m k => by rw [e, un m k]⟩

theorem exists_top {P : Submodule O M₀} (h : ∀ f, f ∈ P) (s : P →ₗ[O] M) : ∃ t : M₀ →ₗ[O] M, ∀ f, t f = s ⟨f, h f⟩ := ⟨s ∘ₗ LinearMap.codRestrict P .id h, fun _ => rfl⟩

theorem end_dvd {n : ℕ} (reg : IsSMulRegular M n) {b : Module.End O M} (h : ∀ v, ∃ w, n • w = b v) : (n : Module.End O M) ∣ b := by
  choose f e using h
  exact ⟨⟨⟨f, fun _ _ => reg (by simp only [smul_add, e, map_add])⟩, fun _ _ => reg (by simp only [smul_comm n, e, map_smul]; rfl)⟩, LinearMap.ext fun v => (e v).symm⟩

theorem exists_baseChange_tensor_smul_end {A' : Type} [CommRing A'] [Algebra O A] [Algebra O A'] (f : A →+* A') (h : ∀ c, algebraMap O A' c = f (algebraMap O A c)) (_ : Module.Free A (A ⊗[O] M)) :
    ∃ η : A ⊗[O] M →ₛₗ[f] A' ⊗[O] M, Sh.IsBC η ∧ ∀ (c : A) (b : Module.End O M) v, η (c • b.baseChange A v) = f c • b.baseChange A' (η v) := by
  let _ := f.toAlgebra
  have : IsScalarTower O A A' := .of_algebraMap_eq h
  let E := TensorProduct.AlgebraTensorModule.cancelBaseChange O A A' A' M
  obtain ⟨η, e⟩ : ∃ η : A ⊗[O] M →ₛₗ[f] A' ⊗[O] M, ∀ v, η v = E (1 ⊗ₜ v) :=
    ⟨⟨⟨fun v => E (1 ⊗ₜ v), by simp [TensorProduct.tmul_add]⟩, fun c v => by simp only [TensorProduct.tmul_smul]; rw [← algebraMap_smul A' c, map_smul]; rfl⟩, fun _ => rfl⟩
  refine ⟨η, ⟨_, Module.Free.chooseBasis A _, ((Module.Free.chooseBasis A (A ⊗[O] M)).baseChange A').map E, by simp [e]⟩, fun c b v => (η.map_smulₛₗ ..).trans (congrArg _ ?_)⟩
  induction v with
  | zero => simp only [map_zero]
  | tmul => simp [e, E]
  | add _ _ a b => simp only [map_add, a, b]
end

variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {s : Bool} {𝒱 : Weight N} (Q : Piece K s 𝒱)
  {A : Type} [CommRing A]

theorem two_lt : 2 < p := lt_of_lt_of_le (by norm_num) (Fact.out : 7 ≤ p)

def mk : Q.hi →ₗ[(NormalClosureIntegers K)[X]] Q.M := (Q.lo.comap Q.hi.subtype).mkQ
theorem mk_onto : Surjective (mk Q) := Submodule.mkQ_surjective _
theorem mk_eq {f g} : mk Q f = mk Q g ↔ f.1 - g.1 ∈ Q.lo := Submodule.Quotient.eq (Q.lo.comap Q.hi.subtype)
theorem mk_zero {f} : mk Q f = 0 ↔ f.1 ∈ Q.lo := Submodule.Quotient.mk_eq_zero (Q.lo.comap Q.hi.subtype)
theorem rho_mk {x} (h : x ∈ mon K N) (f) : Q.ρ x (mk Q f) = mk Q ⟨_, Q.act_hi x h _ f.2⟩ := by rw [show Q.ρ x = _ from dif_pos h]; rfl

theorem piece_dvd : ∃ c : ℕ, ∀ (d : GL (Fin N) K →₀ NormalClosureIntegers K) (t : GL (Fin N) K → GL (Fin N) K) (e : ℕ), (∀ x ∈ d.support, t x ∈ mon K N) →
    (∀ f ∈ Q.hi, ∃ g, (d.sum fun x a => Polynomial.C a • Crit.act s 𝒱 (t x) f) - p ^ (e + c) • g ∈ Q.lo) →
    (p : Module.End (NormalClosureIntegers K)[X] Q.M) ^ e ∣ d.sum fun x a => Polynomial.C a • Q.ρ (t x) := by
  refine Q.bdd.imp fun c bd d t e m h => ?_
  rw [← Nat.cast_pow]
  refine end_dvd (.pow e (.of_right_eq_zero_of_smul ((mk_onto Q).forall.2 fun f z => ?_))) ((mk_onto Q).forall.2 fun f => ?_)
  · exact (mk_zero Q).2 (Q.sat _ ((mk_zero Q (f := p • f)).1 ((map_nsmul ..).trans z)))
  obtain ⟨g, k⟩ := h f f.2
  have (x) (h : x ∈ d.support) : ∃ v : Q.hi, v.1 = Crit.act s 𝒱 (t x) f ∧ Q.ρ (t x) (mk Q f) = mk Q v := ⟨⟨_, _⟩, rfl, rho_mk Q (m x h) f⟩
  choose! v a b using this
  obtain ⟨F, a, b⟩ : ∃ F : Q.hi, F.1 = (d.sum fun x a => Polynomial.C a • Crit.act s 𝒱 (t x) f) ∧ (d.sum fun x a => Polynomial.C a • Q.ρ (t x)) (mk Q f) = mk Q F :=
    ⟨d.sum fun x a => Polynomial.C a • v x, (map_finsuppSum Q.hi.subtype ..).trans (Finsupp.sum_congr fun x h => by rw [← a x h]; rfl),
      by rw [LinearMap.finsupp_sum_apply, map_finsuppSum]; exact Finsupp.sum_congr fun x h => by rw [map_smul, ← b x h]; rfl⟩
  rw [← a] at k
  refine ⟨mk Q ⟨_, bd g _ ((Submodule.sub_mem_iff_right _ F.2).1 (Q.le k))⟩, ?_⟩
  rw [b, ← map_nsmul, eq_comm, mk_eq]
  rwa [pow_add, mul_smul] at k

theorem small_dvd {f : Crit K s 𝒱} {e : ℕ} (l : ∀ ω : AffinoidPoint K N, ω.w = 0 → ‖f ω‖ ≤ (p : ℝ)⁻¹ ^ e) : ∃ g g', f - p ^ e • g = (.X : (NormalClosureIntegers K)[X]) • g' := by
  obtain ⟨q, b, h⟩ := CofactorAnalyticity.extend two_lt le_rfl (Crit.mem_fil.1 (Crit.fil_top.ge (Submodule.mem_top (x := f)))) (pow_le_one₀ (by positivity) CritCl.p1.le) l
  obtain ⟨g, k⟩ := Crit.pow_dvd_iff.2 b
  exact ⟨g, k ▸ (Crit.X_dvd_iff K s 𝒱 two_lt).2 fun ω z => by simp [h ω z]⟩

theorem piece_kill {a : (NormalClosureIntegers K)[X]} (h : ∀ f, a • f ∈ Q.lo) : algebraMap _ (Module.End (NormalClosureIntegers K)[X] Q.M) a = 0 :=
  LinearMap.ext ((mk_onto Q).forall.2 fun f => ((mk Q).map_smul a f).symm.trans ((mk_zero Q).2 (h f)))

variable (k : ℤ) (j : NormalClosureIntegers K →+* A)

def PieceEndomorphismsAct (M : LocalMonoidModule N A K) (w : A) : Prop := ∃ β : Module.End (NormalClosureIntegers K)[X] Q.M →+* Module.End A M.M,
  (∀ a : (NormalClosureIntegers K)[X], β (algebraMap _ _ a) = a.eval₂ j w • 1) ∧ ∀ x ∈ mon K N, M.A x = j (normUnitPart (x.val.det ^ k)) • β (Q.ρ x)

theorem acts_piece : PieceEndomorphismsAct Q k j (.of Q.ρ k j 0) 0 := by
  let _ := (Polynomial.eval₂RingHom j 0).toAlgebra
  obtain ⟨β, a, b⟩ := exists_tensor (O := (NormalClosureIntegers K)[X]) (M := Q.M) (A := A) (s := .id) surjective_id (map_zero _) fun f h => ⟨0, h.trans (smul_zero _).symm⟩
  exact ⟨β, a, fun x _ => congrArg (j (normUnitPart (x.val.det ^ k)) • ·) (b (Q.ρ x) (Q.ρ x) fun _ => rfl)⟩

theorem acts_of {M : Type} [AddCommGroup M] [Module (NormalClosureIntegers K)[X] M] (ρ : GL (Fin N) K → Module.End (NormalClosureIntegers K)[X] M) {t : M →ₗ[(NormalClosureIntegers K)[X]] Q.M} (o : Surjective t) {m : ℕ}
    (ker : ∀ f, t f = 0 → ∃ g, f = (.X ^ m : (NormalClosureIntegers K)[X]) • g) (h : ∀ x ∈ mon K N, ∀ f, t (ρ x f) = Q.ρ x (t f)) {w : A} (z : w ^ m = 0) : PieceEndomorphismsAct Q k j (.of ρ k j w) w := by
  let _ := (Polynomial.eval₂RingHom j w).toAlgebra
  obtain ⟨β, a, b⟩ := exists_tensor (A := A) o (a := .X ^ m) ((Polynomial.eval₂_X_pow j w).trans z) ker
  exact ⟨β, a, fun x m => congrArg (j (normUnitPart (x.val.det ^ k)) • ·) (b (Q.ρ x) (ρ x) (h x m))⟩

theorem acts_jet {m : ℕ} (hi : Q.hi = ⊤) (lo : ∀ f, f ∈ Q.lo ↔ ∃ g, f = (.X ^ m : (NormalClosureIntegers K)[X]) • g) {w : A} (z : w ^ m = 0) : PieceEndomorphismsAct Q k j (.of (Crit.act s 𝒱) k j w) w := by
  have mem := Submodule.eq_top_iff'.1 hi
  obtain ⟨t, e⟩ := exists_top mem (mk Q)
  refine acts_of Q k j _ (t := t) ((mk_onto Q).forall.2 fun ⟨f, _⟩ => ⟨f, e f⟩) (fun f h => (lo f).1 ?_) (fun x h f => ?_) z
  · simpa only [e, mk_zero] using h
  · simp only [e, rho_mk Q h]

theorem acts_rows (hi : ∀ f, f ∈ Q.hi ↔ ∃ r, f - Crit.ofRow s 𝒱 r ∈ Q.lo) (lo : ∀ f, f ∈ Q.lo ↔ ∃ g, f = (.X : (NormalClosureIntegers K)[X]) • g) : PieceEndomorphismsAct Q k j (.rows 𝒱 k j) 0 := by
  have z := piece_kill Q fun f => (lo _).2 ⟨f, rfl⟩
  simp only [Crit.X_dvd_iff K s 𝒱 two_lt] at lo
  obtain ⟨ψ, e⟩ : ∃ ψ : ((Emb p K → 𝒱.d) → NormalClosureIntegers K) →ₛₗ[Polynomial.C (R := NormalClosureIntegers K)] Q.hi, ∀ r, ψ r = Crit.ofRow s 𝒱 r :=
    ⟨LinearMap.codRestrict _ ⟨⟨Crit.ofRow s 𝒱, fun _ _ => by simp only [Crit.ofRow, Pi.add_apply, Polynomial.C_add, add_smul, Finset.sum_add_distrib]⟩,
      fun _ _ => by simp only [Crit.ofRow, Pi.smul_apply, smul_eq_mul, Polynomial.C_mul, mul_smul, Finset.smul_sum]⟩
      fun r => (hi (Crit.ofRow s 𝒱 r)).2 ⟨r, by rw [sub_self]; exact zero_mem _⟩, fun _ => rfl⟩
  obtain ⟨β, a, b⟩ := exists_matrix (ψ := (mk Q).comp ψ) ⟨(injective_iff_map_eq_zero _).2 fun r h => Crit.ofRow_inj K s 𝒱 two_lt ((lo _).1 (e r ▸ (mk_zero Q).1 h)),
    (mk_onto Q).forall.2 fun f => ((hi f).1 f.2).imp fun r h => ((mk_eq Q).2 (by rwa [e])).symm⟩ j
  refine ⟨β, fun c => ?_, fun x h => congrArg (j (normUnitPart (x.val.det ^ k)) • ·) (b (Q.ρ x) (rho 𝒱 x) fun r => ?_)⟩
  · rw [Polynomial.eval₂_at_zero]
    refine a _ _ fun v => ?_
    conv_lhs => rw [← c.X_mul_divX_add, map_add, map_mul, z, zero_mul, zero_add]
    rfl
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, rho_mk Q h, mk_eq, lo]
    exact fun ω z => by simp only [e, Crit.sub_apply, Crit.act_ofRow two_lt h r z, sub_self]

theorem piece_act : IsAct (mon K N) fun g => Q.ρ g :=
  have h := Piece.isSub ⟨s, 𝒱, true, 0⟩ Q
  isAct_iff.2 ⟨iwahori_le_monoid, h.one, h.mul⟩

theorem piece_smooth (n : ℕ) : ∀ᶠ x in nhds 1, ∀ f, ∃ g, Q.ρ x f = f + p ^ n • g := by
  obtain ⟨c, bd⟩ := Q.bdd
  obtain ⟨b, h⟩ := Crit.smooth K s 𝒱 two_lt
  refine Filter.eventually_of_mem (basis_lev.mem (n + c + b)) fun x m => (mk_onto Q).forall.2 fun f => ?_
  obtain ⟨g, e⟩ := h _ x m f
  replace m := iwahori_le_monoid (lev_le m)
  refine ⟨mk Q ⟨_, bd g _ ((Submodule.add_mem_iff_right _ f.2).1 (e ▸ Q.act_hi x m _ f.2))⟩, ?_⟩
  rw [rho_mk Q m, ← map_nsmul, ← map_add]
  exact congrArg (mk Q) (Subtype.ext (by simp only [Submodule.coe_add, AddSubmonoidClass.coe_nsmul, e, pow_add, mul_smul]))

theorem nonempty_baseChange_piece (fr : Module.Free A (LocalMonoidModule.of Q.ρ k j 0).M) {A' : Type} [CommRing A'] (f : A →+* A') : Nonempty (LocalMonoidModule.LocalModuleBaseChange f (.of Q.ρ k j 0) (.of Q.ρ k (f.comp j) 0)) := by
  let _ := (Polynomial.eval₂RingHom j 0).toAlgebra
  let _ := (Polynomial.eval₂RingHom (f.comp j) 0).toAlgebra
  obtain ⟨η, a, b⟩ := exists_baseChange_tensor_smul_end (O := (NormalClosureIntegers K)[X]) (M := Q.M) f (fun c => by simp [RingHom.algebraMap_toAlgebra]) fr
  exact ⟨η, a, fun g => b _ _⟩

end ArtinAllFields.EF.An.Find
