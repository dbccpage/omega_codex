import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.Epsilon.LocalIntegrality
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.Epsilon.GenericPoint
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.Coefficients
noncomputable section
namespace ArtinSoluble.C.Mix.HolomorphicIdentity.EpsilonRatio
open Iwasawa System Function
open Rec (CompletedUnramifiedIntegers iwasawaFunctionRing₂)
open Filter Lines
open PadicHodge (Qp Γ epsL)
open scoped SpreadingBranches

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K : LimitField p} {T : Set (Place p)} {f : ℕ} [NeZero f]
  {E : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] E] {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢]
  {fr : Frame t K} {i : Fin fr.n}

theorem exists_monic_root_of_integral {Y Λ O k R : Type} [CommRing Λ] [CommRing O] [Field k] [Field R] {φ : Y → Λ →+* k} {δ : Y → k}
    (h : (∃ C ≠ 0, IsIntegralFunction φ fun y => C * δ y) ∧ ∃ C ≠ 0, IsIntegralFunction φ fun y => C * (δ y)⁻¹) (ne : ∀ y, δ y ≠ 0) (π : Y → O →+* R) (e : k →+* R) (j : Λ →+* O)
    (hj : ∀ y a, π y (j a) = e (φ y a)) (const : ∀ c, ∃ a, ∀ y, π y a = c) {C} (C0 : C ≠ 0) {u v} (uv : ∀ y, φ y u * φ y v = 1) :
    ∃ μ : Polynomial O, μ.Monic ∧ ∀ y, Root (π y) μ (e (C * φ y u * δ y)) := by
  have key {δ : Y → k} (C u) : (∃ C ≠ 0, IsIntegralFunction φ fun y => C * δ y) → IsIntegralFunction π fun y => e (C * φ y u * δ y) := fun ⟨D, D0, μ, m, h⟩ => by
    obtain ⟨c, hc⟩ := const (e (C / D))
    refine ⟨_, (Polynomial.monic_scaleRoots_iff (c * j u)).2 (m.map j), fun y => .trans ?_ (Polynomial.scaleRoots_eval₂_eq_zero (p := μ.map j) (π y) (s := c * j u) (r := e (D * δ y)) ?_)⟩
    · rw [map_mul (π y), hc, hj, ← map_mul e, ← map_mul e]; dsimp only; congr 2; field_simp
    · rw [Polynomial.eval₂_map, show (π y).comp j = e.comp (φ y) from RingHom.ext (hj y), ← Polynomial.hom_eval₂, h, map_zero]
  obtain ⟨μ, m, a⟩ := key C u h.1
  obtain ⟨ν, n, b⟩ := key C⁻¹ v h.2
  refine ⟨_, m.mul n, fun y => ?_⟩
  specialize uv y
  exact ⟨by simp [C0, ne, left_ne_zero_of_mul_eq_one uv], by rw [Polynomial.eval₂_mul, a, zero_mul],
    by rw [← map_inv₀, mul_inv, mul_inv, inv_eq_of_mul_eq_one_right uv, Polynomial.eval₂_mul, b, mul_zero]⟩

theorem root_union {Y O R ι : Type} [CommRing O] [Field R] [Finite ι] (br : Y → ι) (ok : Y → Prop) (π : Y → O →+* R) (δ : Y → R)
    (h : ∀ x, ok x → ∃ μ : Polynomial O, μ.Monic ∧ ∀ y, ok y → br y = br x → Root (π y) μ (δ y)) : ∃ μ : Polynomial O, μ.Monic ∧ ∀ y, ok y → Root (π y) μ (δ y) := by
  have := Fintype.ofFinite (br '' {y | ok y})
  choose x o e using fun b : br '' {y | ok y} => b.2
  choose μ m H using fun b => h _ (o b)
  exact ⟨∏ b, μ b, Polynomial.monic_prod_of_monic _ _ fun b _ => m b, fun y k => (H ⟨_, y, k, rfl⟩ y k (e ⟨_, y, k, rfl⟩).symm).dvd (Finset.dvd_prod_of_mem μ (Finset.mem_univ _))⟩

abbrev tws (ν : Rec.Char p (Cl K.toSubgroup T)) : Z.Twist K := ν.comp (toCl _ T)

open IsLocalRing in
variable (E) in
theorem exists_coef (hT : IsLevel K T) (𝒞 : Z.Coeffs B) : ∃ (W : Type) (_ : CommRing W) (_ : IsDomain W) (_ : Algebra ℤ_[p] W) (_ : Algebra W (𝕌 p)),
    Coef p W ∧ CA.IsCNL W ∧ PComplete p W ∧ Inside W 𝒞 ∧ ∃ φ : Rec.Char p (Cl K.toSubgroup T) → _ →+* ℂ_[p],
      (∀ ν x, algebraMap _ _ (φ ν x) = ev T W (tws ν) x) ∧ ∀ f ∈ iwasawaFunctionRing₂ (Cl K.toSubgroup T) (CompletedUnramifiedIntegers p E), ∃ c, ∀ ν, φ ν c = f ν := by
  have := zpFinite hT
  let zA : Algebra ℤ_[p] (CompletedUnramifiedIntegers p E) := (((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom).codRestrict _ fun a => show algebraMap ℚ_[p] ℂ_[p] a ∈ CompletedUnramifiedIntegers p E from
    ⟨(IsAlgClosed.lift : Rec.Emb p E).commutes a ▸ Rec.LF.emb_mem_Wf _ _, (norm_algebraMap' ℂ_[p] (a : ℚ_[p])).trans_le a.2⟩).toAlgebra
  obtain ⟨xA, e⟩ : ∃ _ : Algebra (CompletedUnramifiedIntegers p E) (𝕌 p), ∀ x : CompletedUnramifiedIntegers p E, algebraMap _ (𝕌 p) x = algebraMap ℂ_[p] _ x.1 :=
    ⟨((algebraMap ℂ_[p] (𝕌 p)).comp (CompletedUnramifiedIntegers p E).subtype).toAlgebra, fun _ => rfl⟩
  have co : Coef p (CompletedUnramifiedIntegers p E) := {
    dvr := inferInstance
    faithful := (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b h => Subtype.ext ((algebraMap ℂ_[p] (𝕌 p)).injective (by rwa [← e, ← e]))
    le a := by rw [e, norm_algebraMap']; exact a.2.2
    lt a h := by rwa [e, norm_algebraMap', ← not_le, ← Rec.IwasawaFamilies.isUnit_iff]
    zp a := e _ }
  have : IsAdicComplete (maximalIdeal (CompletedUnramifiedIntegers p E)) (CompletedUnramifiedIntegers p E) := by
    obtain ⟨π, h⟩ := IsDiscreteValuationRing.exists_irreducible (CompletedUnramifiedIntegers p E)
    obtain ⟨J, c, -, lt, mem⟩ := Rec.IwasawaFamilies.exists_ideal {π}
    simp only [← not_le, ← Rec.IwasawaFamilies.isUnit_iff] at lt mem
    rwa [(h.maximalIdeal_eq.trans_le (J.span_singleton_le_iff_mem.2 (mem π (by simp) h.not_isUnit))).antisymm lt]
  have cn : CA.IsCNL (CompletedUnramifiedIntegers p E) := {}
  exact ⟨CompletedUnramifiedIntegers p E, inferInstance, inferInstance, zA, xA, co, cn, inferInstance, Crit.inside E 𝒞 fun b => ⟨fun _ => b, e b ▸ .const _⟩, fun ν => ν.val,
    fun ν => DFunLike.congr_fun ((SpreadingBranches.isPt_comp hT ν).eq_ev hT ⟨(algebraMap ℂ_[p] (𝕌 p)).comp (ν.val (R := CompletedUnramifiedIntegers p E)),
      fun r => (congrArg (algebraMap ℂ_[p] (𝕌 p)) (ν.val_algebraMap r)).trans (e r).symm⟩ fun g => congrArg (algebraMap ℂ_[p] (𝕌 p)) (ν.val_of _)),
    fun f ⟨c, h⟩ => ⟨c, congrFun h⟩⟩

variable (hE : E.fixingSubgroup = fr.H i) (A : Rec.Ab E 𝒢) (𝒞 : Z.Coeffs B) (D : Pres T fr i)
include hE

theorem exists_dat (hT : IsLevel K T) : ∃ (W : Type) (_ : CommRing W) (_ : IsDomain W) (_ : Algebra ℤ_[p] W) (_ : Algebra W (𝕌 p)),
    Coef p W ∧ CA.IsCNL W ∧ PComplete p W ∧ Inside W 𝒞 ∧
    ∃ R : Dat A (Rec.Char p (Cl K.toSubgroup T)) (Iwasawa ℤ_[p] (Cl K.toSubgroup T)) (Iwasawa W (Cl K.toSubgroup T)) (Fin ((fr.H i).index + 2)),
      (∀ ν x, algebraMap _ _ (R.φ ν x) = ev T W (tws ν) x) ∧ (∀ ν, R.μ ν = fr.loc (tws ν) i) ∧ (∀ n, R.x n = D.x n) ∧
      ∀ ν n, algebraMap _ _ (R.φ ν (R.j (R.r n))) = ev T ℤ_[p] (tws ν) (D.r n) := by
  have := zpFinite hT
  have pt := SpreadingBranches.isPt_comp hT
  obtain ⟨y, hy⟩ : ∃ y : Rec.Char p (Cl K.toSubgroup T) → _ →+* Qp p, ∀ ν a, emb (y ν a) = ev T ℤ_[p] (tws ν) a := by
    choose y hy using Loc10.exists_algHom (p := p) (𝒢 := Cl K.toSubgroup T)
    exact ⟨fun ν => (y ν).toRingHom, fun ν => DFunLike.congr_fun ((pt ν).eq_ev (W := ℤ_[p]) hT (.comp ⟨emb, fun _ => rfl⟩ (y ν)) fun g => congrArg emb (hy ν _))⟩
  obtain ⟨W, _, _, _, _, _, _, _, ins, φ, hφ, lift⟩ := exists_coef E hT 𝒞
  obtain ⟨κ, hκ⟩ := exists_hom_eq_decAt hE
  obtain ⟨inc, hi⟩ := A.gal_univ _ ((toCl _ T).comp κ)
  have hj (ν a) := (hφ ν _).trans (ev_coeff hT (pt ν) a)
  refine ⟨W, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ins, ⟨φ, y, _, fun ν a => (algebraMap ℂ_[p] (𝕌 p)).injective ((hj ν a).trans (hy ν a).symm), (·.comp inc),
    fun ν => fr.loc (tws ν) i, fun ν g => ?_, fun f => lift _ ?_, (D.x ·), fun n => hE.ge (D.x n).2, D.r, D.u, D.u_x, fun g => ?_, fun ν => ?_⟩,
    hφ, fun _ => rfl, fun _ => rfl, fun _ _ => hj ..⟩
  · exact congrArg ν ((congrArg (toCl _ T) (hκ g).2).trans (DFunLike.congr_fun hi g).symm)
  · exact Rec.IwasawaFamilies.iwasawa_le_of_isClosed (S := (iwasawaFunctionRing₂ _ (CompletedUnramifiedIntegers p E)).comap (Pi.ringHom fun ν : Rec.Char p (Cl K.toSubgroup T) => Pi.evalRingHom _ (ν.comp inc)))
      ((Rec.iwasawaFunctionRing₂.isClosed (𝒢 := Cl K.toSubgroup T) (R := CompletedUnramifiedIntegers p E)).preimage (by exact continuous_pi fun ν => continuous_apply (ν.comp inc))) (fun _ h => Rec.iwasawaFunctionRing₂.const_mem h) (fun g => Rec.iwasawaFunctionRing₂.toC_mem_iwasawa (inc g)) f.2
  · exact (two hT D (hE.le g.2)).imp fun w e ν => emb.injective (by rw [hy, dotProduct_comm, e _ (pt ν)])
  · rw [hE]; exact D.iff _ (pt ν) _ (hy ν)

omit hE in
theorem van_up {Λ X β N : Type} [CommRing Λ] [Fintype N] {φ : Λ →+* ℂ_[p]} {ψ : Λ →+* 𝕌 p} (e : ∀ x, algebraMap _ _ (φ x) = ψ x) {P Q : X → Prop} {c : X → N → Qp p} {Φ} :
    (∀ v : β → _, (∀ b h, P h → Q h → v b ⬝ᵥ (fun n => emb (c h n)) = 0) → evalAtVectors ψ v Φ = 0) ↔
      ∀ v : β → _, (∀ b h, P h → Q h → v b ⬝ᵥ (fun n => algebraMap _ ℂ_[p] (c h n)) = 0) → evalAtVectors φ v Φ = 0 := by
  obtain rfl : (algebraMap _ _).comp φ = ψ := RingHom.ext e
  refine Iff.trans (.symm ?_) ((Spread.van_ann (fun _ : β => c '' {h | P h ∧ Q h}) (𝕃 := 𝕌 p) ⟨algebraMap ℂ_[p] (𝕌 p), fun _ => rfl⟩ Φ φ).trans ?_) <;>
    exact forall_congr' fun v => imp_congr_left (forall_congr' fun b => Set.forall_mem_image.trans (forall_congr' fun _ => and_imp))

include 𝒞 in
set_option maxHeartbeats 600000 in
theorem exists_roots (sp : CanSpread t K f) (wide : Wide t K T) (z : P.Roots p) (U : Rec.Unif p E) {m m'} {s : Fin m → Γ p} {s' : Fin m' → Γ p} (hm : 0 < m) (hm' : 0 < m')
    (bij : Bijective (Sum.elim (Rec.emb E ∘ s) (Rec.emb E ∘ s'))) (l : Loc.Lists (fr.H i) (fr.typ i) s') (e) {C : ℂ_[p]} (C0 : C ≠ 0) (a : 𝒢) :
    ∃ μ : Polynomial (boundedHolomorphicSubalgebra₂ K T), μ.Monic ∧ ∀ χ, IsPt T χ → Ok fr i χ → ∃ ψ, Loc10.IsLoc A ψ (fr.loc χ i) ∧ ∀ k, Rec.HasIntegerWeights (ψ.on A.art) k →
      (∀ j, 1 ≤ k (Rec.emb E (s j))) → (∃ a ≠ 0, Rec.smooth (ψ.on A.art) k a ≠ 1) → Rec.gammaStar z U (ψ.on A.art) k ≠ 0 →
      ∃ ρ, Root (atPt χ) μ (algebraMap ℂ_[p] _ (C * ψ.toC a * ((-1) ^ (∑ j, k (Rec.emb E (s' j))) * Rec.gammaStar z U (ψ.on A.art) k * ρ))) ∧
      ∀ {c : Fin m → _} {Ω : Fin m → _} {h : Fin m' → _}, (∀ j, IsExpAt z (fr.H i) (fr.loc χ i) (s j) (c j) (Ω j)) → (∀ j, h j ∈ Loc.Z1 fr χ i) → ∀ w,
        algebraMap ℂ_[p] _ (∏ j, (Ω j)⁻¹) * emb (wd e (fun a n => Option.elim' (fun g => (fr.loc χ i g).1 - 1) c a (D.x n)) fun a n => Option.elim' w h a (D.x n)) =
          algebraMap ℂ_[p] _ ρ * (algebraMap ℂ_[p] _ (Matrix.of fun a b => expStar z (fr.loc χ i) (s' a) (h b)).det * ∑ n, ev T ℤ_[p] χ (D.r n) * emb (w (D.x n))) := by
  have hT := wide.level
  have := zpFinite hT
  have pt := SpreadingBranches.isPt_comp hT
  have des {χ : Z.Twist K} (h : IsPt T χ) : ∃ ν, tws (T := T) ν = χ := (PointsOnArcs.descend h).imp fun _ => DFunLike.ext _ _
  obtain ⟨W, _, _, _, _, _, _, _, ins, R, hφ, hμ, hx, hr⟩ := exists_dat hE A 𝒞 D hT
  have hZ (ν) : R.Z ν = Loc.Z1 fr (tws ν) i := by rw [Dat.Z, hμ, hE]
  have co (h) : R.co h = fun n => algebraMap (Qp p) _ (h (D.x n)) := funext fun n => by rw [← hx]; rfl
  have reg {ν} (ok : Ok fr i (tws ν)) : R.Reg z s' ν := ⟨fun j => hμ ν ▸ ok.wt _ (l.off j), by
    rw [hZ, hμ]; exact expStar_independent z B.odd l.isOpen (Loc.isChar ..) l.inj (mt (Loc.exceptional_subtype_val (Φ := (fr.typ i)ᶜ) l.off) ok.gen) fun j => ok.wt _ (l.off j)⟩
  choose ρ st using Dat.Pt.exists_ratio (D := R) (z := z) (U := U) hm hm' bij e
  have := IsFiniteZpModule.finite_torsion (p := p) (G := Cl K.toSubgroup T)
  have := (Rec.IwasawaFamilies.exists_dual (Qp p) (CommGroup.torsion (Cl K.toSubgroup T))).1
  refine (root_union (fun q : R.Pt z U s s' => q.ξ.toMonoidHom.comp (CommGroup.torsion _).subtype) (fun q => Ok fr i (tws q.ξ)) (fun q => atPt (O := boundedHolomorphicSubalgebra₂ K T) (tws q.ξ))
    (fun q => algebraMap ℂ_[p] _ (C * (R.ψ q.ξ).toC a * (q.γ * ρ q))) fun q ok => ?_).imp fun μ H => ⟨H.1, fun χ h ok => ?_⟩
  swap
  · obtain ⟨ν, rfl⟩ := des h
    refine ⟨_, hμ ν ▸ R.loc ν, fun k w pos sm ne => ?_⟩
    obtain ⟨q, rfl, rfl⟩ := (reg ok).exists_pt w pos sm ne
    refine ⟨ρ q, by rw [← q.crit.eq]; exact H.2 q ok, fun {c Ω h} ex mem w => ?_⟩
    have := congrArg (algebraMap ℂ_[p] (𝕌 p)) (q.wedge (st q) (c := c) (Ω := Ω) (h := h) (by rwa [hμ, hE]) (by rwa [hZ]) (R.co w))
    simp only [map_mul, map_wd, dotProduct, map_sum, comp_apply, hr, co, Dat.cb, hμ] at this
    exact .trans (congrArg _ ((map_wd ..).trans (congrArg₂ _ (by ext (_ | _) <;> rfl) (by ext (_ | _) <;> rfl)))) this
  obtain ⟨𝔽, _, tw, x, G⟩ := exists_generic sp ins wide D z (Option (Fin m')) (pt q.ξ) ok
  obtain ⟨d, hd, hart⟩ := exists_charts W hE sp.mu wide (by
    obtain ⟨γ, h⟩ := A.exists_free
    choose g hg using fun j => A.gal_surj (γ j)
    choose π a b using h
    exact ⟨g 0, g 1, (π 0).comp A.gal, (π 1).comp A.gal, by simp [hg, a, b 1 0]⟩)
  replace hd (ν c) : R.φ ν (d c) = Loc10.den A (A.gal c.1) (A.gal c.2) (R.ψ ν) := by
    rw [(algebraMap ℂ_[p] (𝕌 p)).injective ((hφ ν _).trans (hd _ (pt ν) c)), ← hμ, R.loc, R.loc, ← A.eps_gal, map_mul, map_sub, map_sub, map_one]; rfl
  have gen := Dat.gen hm hm' hd (x := x) (S := {ν | OnBranch T (tws q.ξ) (tws ν) ∧ Ok fr i (tws ν)}) (fun _ h => reg h.2) q ⟨⟨pt _, fun _ _ => rfl⟩, ok⟩
    (hart tw (pt q.ξ) fun c e χ br ok => (evl_apply_C ..).symm.trans ((G _).2 ((evl_apply_C ..).trans e) χ br ok 0 fun _ _ _ _ => zero_dotProduct _))
    (fun Φ H => (G Φ).1 fun χ br ok w => by
      obtain ⟨ν, rfl⟩ := des br.1
      simp only [hZ, hμ, co] at H
      exact (van_up (hφ ν)).2 fun v hv => H ν ⟨br, ok⟩ w v fun b h m k => hv b h m fun s n => (ok.wt s n).elim (k s))
    fun ν m v hv Φ h => by
      simp only [hZ, hμ, co] at hv
      exact (van_up (hφ ν)).1 ((G Φ).2 h _ m.1 m.2) v fun b h m k => hv h m (fun j => k _ (l.off j)) b
  choose u hu using fun a => R.lift ⟨_, Rec.iwasawaFunctionRing₂.toC_mem_iwasawa a⟩
  obtain ⟨μ, mon, H⟩ := exists_monic_root_of_integral (Dat.intg hm hm' bij hd (q := Subtype.val) (fun y => st y.1) gen) (fun y => mul_ne_zero y.1.crit.ne (st _).ne)
    (fun q => atPt (O := boundedHolomorphicSubalgebra₂ K T) (tws q.1.ξ)) (algebraMap ℂ_[p] _) ((Pi.ringHom fun χ : Z.Twist K => (ev T W χ).toRingHom).codRestrict (boundedHolomorphicSubalgebra₂ K T) (ev_mem_boundedFunctions hT))
    (fun _ _ => (hφ ..).symm) (fun c => ⟨algebraMap _ _ c, fun _ => rfl⟩) C0 (u := u a) (v := u a⁻¹) fun y => by rw [hu, hu]; exact map_mul_eq_one _ (mul_inv_cancel a)
  simp only [hu] at H
  exact ⟨μ, mon, fun r ok e => H ⟨r, ⟨pt _, fun g h => DFunLike.congr_fun e ⟨_, h⟩⟩, ok⟩⟩

end ArtinSoluble.C.Mix.HolomorphicIdentity.EpsilonRatio
