import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.XiLemmas
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.GermDerivations
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.TameTwists
import Gln.ArtinConjecture.AllFields.GaloisPoints.Versality
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas
open ArtinSoluble ArtinSoluble.CA Gal EisensteinContinuation₃.SelmerMatrixPencil Iwasawa IsLocalRing
open Fld.Lev (isFn_one isFn_dε isFn_of_mem)
variable {p m r : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} (S : F.Lev) {A K k : Type} [CommRing A] [PComplete p A] [IsCNL A] [Field k]

structure Model (ρ : MatRep F.G (Fin m) A) (μ : Iwasawa A S.LevelClassGroup) (B B' : Matrix (Fin r) (Fin r) A) : Prop where
  rep : ρ.IsRep A S.set
  gen : Gen S μ ρ
  mat : ∃ (M : Matrix (Fin r) (Fin r) (Iwasawa A S.LevelClassGroup)) (u : _), Presents ((univ S ρ).H1 (Iwasawa A S.LevelClassGroup) S.set (S.set \ E.P)) M u ∧ μ = M.det ∧
    B = M.map (aug A S.LevelClassGroup) ∧ B' = M.map (S.int · F.dε)

abbrev IntDerivation₂ (R : Type) [CommRing R] : Type := Derivation ℤ R R

variable (A) in
theorem exists_derivation_groupRing : ∃ d : S.homs ℤ_[p] → IntDerivation₂ (Iwasawa A S.LevelClassGroup), (∀ η x f, S.IsFn f → S.int (d η x) f = S.int x (η.1 * f)) ∧
    ∀ η g r, d η (of A (S.toCl g) * algebraMap A _ r) = algebraMap A _ (padicIntHom p A (η.1 g)) * (of A (S.toCl g) * algebraMap A _ r) := exists_derivation_iwasawa S A

variable (A) in
theorem exists_cyc : ∃ c : S.homs ℤ_[p], (∀ g, PadicInt.toZMod (c.1 g) = F.σ g) ∧ ∀ {K : Type} [CommRing K] (f : A →+* K), (p : K) = 0 → ∀ μ,
    f (S.int μ c) = f (S.int μ F.dε) ∧ ∀ η : S.homs ℤ_[p], f (S.int μ (c.1 * η.1)) = f (S.int μ (F.dε * η.1)) := by
  obtain ⟨c, m, -, e, -⟩ := F.exists_cyc
  exact ⟨⟨c, m S⟩, e, fun f hp μ => ⟨EisensteinContinuation₃.SelmerMatrixPencil.dvd_iff.1 ((isFn_of_mem (m S)).p_dvd_int_sub μ isFn_dε e) _ f hp, fun η =>
    EisensteinContinuation₃.SelmerMatrixPencil.dvd_iff.1 (((isFn_of_mem (m S)).mul (isFn_of_mem η.2)).p_dvd_int_sub μ (isFn_dε.mul (isFn_of_mem η.2)) (by simp [e, Fld.σ])) _ f hp⟩⟩

variable {S} {ρ : MatRep F.G (Fin m) A} {μ : Iwasawa A S.LevelClassGroup} {B B' : Matrix (Fin r) (Fin r) A}

theorem exists_model (rep : ρ.IsRep A S.set) : ∃ r μ B B', Model (r := r) S ρ μ B B' :=
  have ⟨r, M, u, P, g⟩ := exists_selmerMatrix (univ_rep rep); ⟨r, _, _, _, rep, g, M, u, P, rfl, rfl, rfl⟩

theorem Model.val (h : Model S ρ μ B B') [CommRing K] (f : A →+* K) (hp : (p : K) = 0) :
    (B.map f).det = f (S.int μ 1) ∧ ((B.map f).adjugate * B'.map f).trace = f (S.int μ F.dε) := by
  obtain ⟨M, -, -, rfl, rfl, rfl⟩ := h.mat
  obtain ⟨c, -, e⟩ := exists_cyc S A
  obtain ⟨d, hd, -⟩ := exists_derivation_groupRing S A
  have k (x) : f (S.int x F.dε) = f.comp (aug A S.LevelClassGroup).toRingHom (d c x) := by rw [← (e f hp x).1, ← mul_one c.1, ← hd c x 1 isFn_one, S.int_one]; rfl
  refine ⟨by rw [S.int_one]; exact ((f.comp (aug A S.LevelClassGroup).toRingHom).map_det M).symm, ?_⟩
  rw [k, EisensteinContinuation₃.ConeAux.der_det, AddMonoidHom.map_trace, Matrix.map_mul, map_adj]
  exact congrArg (fun x => Matrix.trace (_ * x)) (Matrix.ext fun _ _ => k _)

theorem rank_add {u} (P : Presents (ρ.H1 A S.set (S.set \ E.P)) B u) (rep : ρ.IsRep A S.set) [CommRing K] [IsCNL K] [Algebra K k] (f : A →+* K) [IsLocalHom f] :
    ((B.map f).map (algebraMap K k)).rank + selmerCorank K S ((ρ.map f).base k) = r := by
  rw [show selmerCorank K S _ = _ from (Mx.presAll (presents_localHom f rep P) k).finrank]
  exact (LinearMap.finrank_range_add_finrank_ker _).trans (by simp)

theorem Model.rank (h : Model S ρ μ B B') [CommRing K] [IsCNL K] [Algebra K k] (f : A →+* K) [IsLocalHom f] {c : ℕ} (hc : c = 0 ∨ c = F.q) {ρ' : MatRep F.G (Fin m) k}
    (e : ∀ g i l, ρ' g i l = algebraMap K k (f (padicIntHom p A (1 + c * F.dε g) * ρ g i l))) :
    ((B + (c : A) • B').map ((algebraMap K k).comp f)).rank + selmerCorank K S ρ' = r := by
  obtain ⟨M, u, P, rfl, rfl, rfl⟩ := h.mat
  have dirac (g) (a : A) : S.int (of A (S.toCl g) * algebraMap A _ a) F.dε = padicIntHom p A (F.dε g) * a := by
    obtain ⟨c, e⟩ := isFn_dε (S := S)
    rw [e, S.int_comp, mul_comm, ← Algebra.smul_def, moment_smul_left _ c.continuous, measureIntegral_of c.continuous, mul_comm]; rfl
  have const (a : A) : S.int (algebraMap A (Iwasawa A S.LevelClassGroup) a) F.dε = 0 := by simpa [show F.dε 1 = 0 by simpa using F.dε_mul 1 1] using dirac 1 a
  have add (x y : Iwasawa A S.LevelClassGroup) : S.int (x + y) F.dε = S.int x F.dε + S.int y F.dε := moment_add_left _ _ isFn_dε.continuous
  obtain ⟨τ, hτ⟩ : ∃ τ : Iwasawa A S.LevelClassGroup →+* A, ∀ x, τ x = aug A _ x + c * S.int x F.dε :=
    ⟨.mk' ⟨⟨fun x => aug A _ x + c * S.int x F.dε, by rw [← map_one (algebraMap A (Iwasawa A S.LevelClassGroup)), const]; simp⟩, fun x y => by
      obtain rfl | rfl := hc <;> simp only [map_mul, S.int_dε_mul] <;> ring⟩ fun x y => by simp [add]; ring, fun _ => rfl⟩
  have := IsLocalHom.of_surjective τ fun a => ⟨algebraMap A _ a, by simp [hτ, const]⟩
  refine (congrArg₂ (fun (x : Matrix _ _ k) y => x.rank + selmerCorank K S y) ?_ ?_).trans (rank_add (k := k) P (univ_rep h.rep) (f.comp τ))
  · ext; simp [hτ]
  · ext g i l
    change _ = algebraMap K k (f (τ (univ S ρ g i l)))
    rw [e, univ_apply, hτ, dirac]
    simp; ring

variable [PerfectField (ResidueField A)] [Algebra A k] [CharP k p] (hS : S.Full) (dp : S.IsDeep) (v : IsVersal A S (ρ.base k) {g | ∃ v, Wild v ∧ g ∈ Dec v})
include hS dp v

theorem versal_aux (rep : ρ.IsRep A S.set) {Λ : Type} [CommRing Λ] [IsCNL Λ] [FFinite p Λ] (a : Λ →+* A) [IsLocalHom a] {R : MatRep F.G (Fin m) Λ} (hR : R.IsRep Λ S.set)
    (e : ∀ g i l, a (R g i l) = ρ g i l) {M M' : Matrix (Fin r) (Fin r) Λ} {u} (P : Presents (R.H1 Λ S.set (S.set \ E.P)) M u) (d : S.homs ℤ_[p] → Derivation ℤ Λ Λ)
    (s : ℤ_[p] →+* Λ) (hd : ∀ η g i l, d η (R g i l) = s (η.1 g) * R g i l) {c : S.homs ℤ_[p]} (hc : ∀ g, PadicInt.toZMod (c.1 g) = F.σ g)
    (hM : ∀ i l, (p : Λ) ∣ d c (M i l) - M' i l) : EisensteinContinuation₃.Versal ((algebraMap A k).comp a) d M M' ∧
      ∀ (D : {η : F.G → ℤ_[p] // Tame S η} → Derivation ℤ A A) (s : ℤ_[p] →+* A) w, algebraMap A k w ≠ 0 → (∀ η g i l, D η (ρ g i l) = s (η.1 g) * (w * ρ g i l)) →
        EisensteinContinuation₃.Versal (algebraMap A k) D (M.map a) (M'.map a) := by
  let := a.toAlgebra
  let := ((algebraMap A k).comp a).toAlgebra
  have : IsScalarTower Λ A k := .of_algebraMap_eq' rfl
  have : IsLocalHom (algebraMap Λ A) := ‹_›
  rw [← show R.base k = ρ.base k by ext g i l; exact congrArg (algebraMap A k) (e g i l), isVersal_extend (hR.base k) A] at v
  have bd (d : Derivation ℤ Λ k) : Mx.Bdd d := (Univ.der_fg (p := p) (by simp) d).imp fun _ h => ⟨h.1, h.2.1⟩
  have hσ (g i l) : (p : Λ) ∣ d c (R g i l) - sigma F Λ g * R g i l := EisensteinContinuation₃.SelmerMatrixPencil.dvd_iff.2 fun K _ z hp => by
    rw [hd, map_mul, map_mul, Gal.sigma, map_natCast, ← hc, ← map_padicInt_eq_toZMod_val hp (z.comp s)]; rfl
  refine ⟨fun C C' h1 h2 h3 h4 o => ?_, fun D s w w0 hD C C' h1 h2 h3 h4 o => ?_⟩
  · exact Prod.mk_eq_zero.1 (Mx.versal bd v P (fun η => Mx.push k (d η)) (fun η => (algebraMap Λ k).comp s ∘ η.1) (fun η g i l => by simp [hd])
      (fun x m z => Tame.span hS dp ⟨m, fun v w g m => z g ⟨v, w, m⟩⟩ ((algebraMap Λ k).comp s) fun η t => Submodule.subset_span ⟨⟨η, t.1⟩, rfl⟩) _ hσ hM (C := (C, C'))
      ⟨h1, h2, (add_comm ..).trans h3, (add_comm ..).trans h4⟩ o)
  · refine Prod.mk_eq_zero.1 (Mx.versal bd v P (fun η => (Mx.push k (D η)).compAlgebraMap Λ) (fun η => algebraMap A k w • ((algebraMap A k).comp s ∘ η.1)) (fun η g i l => ?_)
      (fun x m z => Tame.span hS dp ⟨m, fun v w g m => z g ⟨v, w, m⟩⟩ ((algebraMap A k).comp s) fun η t =>
        (Submodule.smul_mem_iff _ w0).1 (Submodule.subset_span ⟨⟨η, t⟩, rfl⟩)) _ hσ hM (C := (C, C')) ⟨h1, h2, (add_comm ..).trans h3, (add_comm ..).trans h4⟩ o)
    change algebraMap A k (D η (a _)) = _ * algebraMap A k (s _) * algebraMap A k (a _)
    rw [e, hD, map_mul, map_mul]; ring

local instance : IsLocalHom (aug A S.LevelClassGroup).toRingHom := ⟨fun a => (Iwasawa.isUnit_iff a).2⟩

theorem Model.versal (h : Model S ρ μ B B') (D : {η : F.G → ℤ_[p] // Tame S η} → Derivation ℤ A A) (s : ℤ_[p] →+* A) {w} (w0 : algebraMap A k w ≠ 0)
    (hD : ∀ η g i l, D η (ρ g i l) = s (η.1 g) * (w * ρ g i l)) : EisensteinContinuation₃.Versal (algebraMap A k) D B B' := by
  obtain ⟨M, u, P, rfl, rfl, rfl⟩ := h.mat
  obtain ⟨c, hc, e⟩ := exists_cyc S A
  obtain ⟨d, hd, tw⟩ := exists_derivation_groupRing S A
  have := FFinite.of_completeNoetherianLocal p A
  have ex (x) : ∃ y, (p : Iwasawa A S.LevelClassGroup) ∣ d c x - y ∧ S.int x F.dε = aug A _ y := by
    obtain ⟨y, k⟩ := EisensteinContinuation₃.SelmerMatrixPencil.dvd_iff.2 fun _ _ f hp => (e f hp x).1
    refine ⟨d c x - algebraMap A _ (p * y), by simp, ?_⟩
    rw [map_sub, ← S.int_one, hd _ _ _ isFn_one, ← k]; simp
  choose y h1 h2 using ex
  simp only [h2]
  exact (versal_aux hS dp v h.rep (aug A S.LevelClassGroup).toRingHom (univ_rep h.rep) (by simp [univ_apply]) (M' := M.map y) P d ((algebraMap A _).comp (padicIntHom p A))
    (fun η g i l => tw η g _) hc fun _ _ => h1 _).2 D s w w0 hD

theorem Model.sim (h : Model S ρ μ B B') [Field K] (f : A →+* K) (hp : (p : K) = 0) (le : RingHom.ker f ≤ RingHom.ker (algebraMap A k)) (N : Null S (RingHom.ker f) μ)
    (rk : (B.map f).rank + 1 = r) : Sim S (RingHom.ker f) μ := by
  obtain ⟨M, u, P, rfl, rfl, rfl⟩ := h.mat
  obtain ⟨c, hc, e⟩ := exists_cyc S A
  obtain ⟨d, hd, tw⟩ := exists_derivation_groupRing S A
  have := FFinite.of_completeNoetherianLocal p A
  have V := (versal_aux hS dp v h.rep (aug A S.LevelClassGroup).toRingHom (univ_rep h.rep) (by simp [univ_apply]) (M' := M.map (d c)) P d ((algebraMap A _).comp (padicIntHom p A))
    (fun η g i l => tw η g _) hc (by simp)).1.of_ker_le (f.comp (aug A S.LevelClassGroup).toRingHom) fun x m => @le (aug A _ x) m
  have k (x) : f.comp (aug A S.LevelClassGroup).toRingHom x = f (S.int x 1) := by rw [S.int_one]; rfl
  have := fun a b => versal_minor V a b (rk.trans (Fintype.card_fin r).symm)
  simp only [← EisensteinContinuation₃.ConeAux.der_det, k, hd _ _ _ isFn_one, mul_one, fun x (η : S.homs ℤ_[p]) => hd c x _ (isFn_of_mem η.2), e f hp] at this
  obtain ⟨η, ξ, n⟩ := this N.1 N.2
  exact ⟨N, η, ξ, by simpa [sub_eq_zero] using n⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas
