import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Crossing.LocalCharacters
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Theorems.Pencil
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Pencil.Basic
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Filling
import Gln.ArtinConjecture.AllFields.CharacterSpaces.TerminalLink
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.CrossingDeformations
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n m : ℕ} {b : Frame F} {j : Fin (n + 1)} {A B R R' : Type} [CommRing A] [IsCNL A] [CommRing B] [IsCNL B] [CommRing R] [CommRing R']

theorem mem_of_forall_artinianLocal_mem_map [IsLocalRing R] [IsNoetherianRing R] {I : Ideal R} {x : R}
    (H : ∀ (C : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] (q : R →+* C) [IsLocalHom q], q x ∈ I.map q) : x ∈ I := by
  obtain rfl | ne := eq_or_ne I ⊤; · trivial
  have := Ideal.Quotient.nontrivial_iff.2 ne
  have := IsLocalRing.of_surjective' _ (Ideal.Quotient.mk_surjective (I := I))
  refine Ideal.Quotient.eq_zero_iff_mem.1 <| (Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal _).ne_top).le <| Ideal.mem_iInf.2 fun k => ?_
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  nontriviality
  have s := Ideal.Quotient.mk_surjective (I := maximalIdeal (R ⧸ I) ^ k)
  have := IsLocalRing.of_surjective' _ s
  have : IsArtinianRing (_ ⧸ maximalIdeal (R ⧸ I) ^ k) := (isArtinianRing_iff_isNilpotent_maximalIdeal _).2
    ⟨k, by rw [← map_maximalIdeal_of_surjective _ s, ← Ideal.map_pow, Ideal.map_quotient_self]; rfl⟩
  have := @H _ _ _ _ _ (.of_surjective ((Ideal.Quotient.mk (maximalIdeal (R ⧸ I) ^ k)).comp (Ideal.Quotient.mk I)) (s.comp Ideal.Quotient.mk_surjective))
  rwa [← Ideal.map_map, Ideal.map_quotient_self, Ideal.map_bot] at this

def Tr (f : A →+* R) (ρ : MatRep F.G (Fin m) R) (γ : S.U₀ → R) : Prop := letI := f.toAlgebra
  ∃ b c s s' e, IsArrow A S ρ b s false ∧ IsArrow A S ρ.dual c s' true ∧ IsCorner A S b c e ∧ ∀ a : S.U₀, γ a = triple S b c s s' e a

variable {γ γ' : S.U₀ → R}
section
variable {ρ ρ' : MatRep F.G (Fin m) R}

theorem arrow_conj [Algebra A R] {b s d} (h : IsArrow A S ρ b s d) (U) (e : ∀ g, U * ρ g = ρ' g * U) : IsArrow A S ρ' (U *ᵥ b ·) (U *ᵥ s ·) d :=
  ⟨⟨fun g g' => show _ = _ + ρ' g *ᵥ _ by simp [Mx.col_mul h, mulVec_add, e], h.mem.cont.map (U.mulVecLin.restrictScalars A),
    fun g m => by simp [h.mem.unr g m]⟩, fun v m u g k => by simp [h.split v m u g k, mulVec_sub, e]⟩

theorem arrow_add [Algebra A R] {b s b' s' d} (h : IsArrow A S ρ b s d) (h' : IsArrow A S ρ b' s' d) (r : R) : IsArrow A S ρ (b + r • b') (s + r • s') d :=
  ⟨add_mem h.mem (Submodule.smul_mem _ r h'.mem), fun v m u g k => by
    simp only [Pi.add_apply, Pi.smul_apply, h.split v m u g k, h'.split v m u g k, mulVec_add, mulVec_smul]; module⟩

theorem Tr.conj {f : A →+* R} (U : GL (Fin m) R) (e : ∀ g, SemiconjBy U.1 (ρ g) (ρ' g)) (h : Tr f ρ γ) : Tr f ρ' γ := by
  let _ := f.toAlgebra
  obtain ⟨b, c, s, s', k, hb, hc, hk, H⟩ := h
  have dot (x y) : (U⁻¹.1ᵀ *ᵥ x) ⬝ᵥ U.1 *ᵥ y = x ⬝ᵥ y := by rw [mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, U.inv_mul, one_mulVec]
  refine ⟨_, _, _, _, k, arrow_conj hb _ e, arrow_conj hc U⁻¹.1ᵀ fun g => ?_, ⟨by simpa only [dot] using hk.mul, hk.cont, hk.unr⟩,
    by simpa only [triple, thetaAt, dot] using H⟩
  show _ * (ρ g⁻¹)ᵀ = (ρ' g⁻¹)ᵀ * _
  rw [← transpose_mul, ← transpose_mul, (e _).units_inv_symm_left.eq]

theorem tr_extend [PComplete p A] (f1 : F.F1) (l1 : S.L1) (φ : A →+* B) [l : IsLocalHom φ] {f : B →+* R} (hρ : letI := (f.comp φ).toAlgebra; ρ.IsRep A S.set) :
    Tr f ρ γ ↔ Tr (f.comp φ) ρ γ := by
  algebraize [φ, f, f.comp φ]
  have : IsLocalHom (algebraMap A B) := l
  have ar {ρ : MatRep F.G (Fin m) R} (hρ : ρ.IsRep A S.set) {b s d} : IsArrow B S ρ b s d ↔ IsArrow A S ρ b s d :=
    have e := hρ.cocycles_extend (K := F.K) B S.isLevel.1
    ⟨fun h => ⟨e.le h.1, h.2⟩, fun h => ⟨e.ge h.1, h.2⟩⟩
  have co {b c : F.G → Fin m → R} {e} (h : IsCorner A S b c e) : IsCorner B S b c e := ⟨h.1, h.2.extend (IsCont.jacobson_le _), h.3⟩
  refine exists₄_congr fun b c s s' => ⟨fun ⟨e, hb, hc, he, H⟩ => ?_, fun ⟨e, hb, hc, he, H⟩ => ⟨e, (ar hρ).2 hb, (ar hρ.dual).2 hc, co he, H⟩⟩
  obtain ⟨e', he'⟩ := IsArrow.exists_corner hρ ((ar hρ).1 hb) ((ar hρ.dual).1 hc) f1 l1
  exact ⟨e', (ar hρ).1 hb, (ar hρ.dual).1 hc, he', fun a => (H a).trans (Mx.indep (hρ.extend B) hb hc he (co he') a.2.1).symm⟩
end

theorem Tr.cross [IsLocalRing R] {Λ : Type} [CommRing Λ] {𝓔 : Eis Λ S.U₀} {Pn : Pencil 𝓔 m} {ψ : Λ →+* R}
    (h' : Tr (ψ.comp Pn.f) (Pn.M.map (ψ.comp Pn.f)) γ') (h : Pn.IsTriple ψ γ) (good : 𝓔.Good ((maximalIdeal R).comap ψ)) (a a') :
    γ a * γ' a' = γ a' * γ' a := by
  let _ := (ψ.comp Pn.f).toAlgebra
  obtain ⟨⟨a₀, u⟩, b, c, s, t, e, hb, hc, he, H⟩ := id h
  obtain ⟨b', c', s', t', e', hb', hc', he', H'⟩ := h'
  obtain ⟨e₁, h₁⟩ := IsArrow.exists_corner (Pn.isRep.base R) hb' hc Pn.f1 Pn.l1
  obtain ⟨e₂, h₂⟩ := IsArrow.exists_corner (Pn.isRep.base R) hb hc' Pn.f1 Pn.l1
  let G (x y : R) (a : S.U₀) := γ a + x * triple S b' c s' t e₁ a + y * (triple S b c' s t' e₂ a + x * γ' a)
  have key (x y) (u : IsUnit (G x y a₀)) : γ a * G x y a' = γ a' * G x y a := by
    suffices Pn.IsTriple ψ (G x y) by obtain ⟨c, e⟩ := h.unique good this; rw [e, e]; ring
    refine ⟨⟨_, u⟩, _, _, _, _, fun g => e g + x * e₁ g + y * (e₂ g + x * e' g), arrow_add hb hb' x, arrow_add hc hc' y, ⟨fun g k => ?_,
      (he.2.add ((IsCont.const x).mul h₁.2)).add ((IsCont.const y).mul (h₂.2.add ((IsCont.const x).mul he'.2))),
      fun g m => by simp [he.3 g m, he'.3 g m, h₁.3 g m, h₂.3 g m]⟩, fun a => ?_⟩
    · simp [he.1, he'.1, h₁.1, h₂.1]; ring
    simp only [G, H, H', triple, Finset.mul_sum, ← Finset.sum_add_distrib, thetaAt]
    exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp <;> ring
  have two : IsUnit (2 : R) := by
    obtain ⟨k, e⟩ := (Fact.out : p.Prime).odd_of_ne_two F.odd
    have : residue R (ψ 𝓔.p) = 0 := (residue_eq_zero_iff _).2 (good.le (Ideal.subset_span (.inl rfl)))
    rw [Pn.p_eq.trans e, map_natCast] at this
    exact (residue_ne_zero_iff_isUnit _).1 fun z => by simp [z] at this
  have pick {r : R} (u : IsUnit r) (s) : ∃ x, IsUnit x ∧ IsUnit (r + x * s) :=
    (isUnit_or_isUnit_of_isUnit_add (a := r + 1 * s) (b := r + -1 * s) (by convert two.mul u using 1; ring)).elim (⟨_, isUnit_one, ·⟩) (⟨_, isUnit_one.neg, ·⟩)
  obtain ⟨x, ux, hx⟩ := pick u (triple S b' c s' t e₁ a₀)
  obtain ⟨z, uz, hz⟩ := pick u (triple S b c' s t' e₂ a₀)
  obtain ⟨y, uy, hy⟩ : ∃ y, IsUnit y ∧ IsUnit (G x y a₀) := pick hx _
  refine ((ux.mul uy).mul uz).mul_left_cancel ?_
  linear_combination (norm := (simp only [G]; ring1)) z * key x y hy - z * key x 0 (by simpa [G] using hx) - y * key 0 z (by simpa [G] using hz)

theorem local_pull {Γ Δ : Type} [CommGroup Γ] [TopologicalSpace Γ] [CommGroup Δ] [TopologicalSpace Δ] [IsFiniteZpModule p Δ] {x : Pt O Γ R}
    (h : IsLocalHom x) (φ : Δ →ₜ* Γ) : IsLocalHom (x.pull φ) := ⟨fun _ u => (Iwasawa.isLocalHom_push φ).1 _ (h.1 _ u)⟩

variable (S) in
def IsFlaggedPoint (f : A →+* R) (P : GPt F n R) : Prop := letI := f.toAlgebra; IsFlagged S A P

theorem IsFlaggedPoint.extend {φ : A →+* B} {f : B →+* R} {P : GPt F n R} (l : IsLocalHom φ) (h : IsFlaggedPoint S (f.comp φ) P) : IsFlaggedPoint S f P := by
  algebraize [φ, f, f.comp φ]
  exact ⟨h.1, h.2, fun _ _ => (h.3 ..).extend (IsCont.jacobson_le φ), fun _ => (h.4 _).extend (IsCont.jacobson_le φ), h.5, h.6, h.7, h.8, h.9⟩

theorem isFlaggedPoint_map {P : GPt F n A} (h : IsLocPt b S P) (f : A →+* R) : IsFlaggedPoint S f (P.map f) := by
  let _ := f.toAlgebra
  exact IsFlagged.map (A' := A) (f := f) (.id A) le_rfl (fun _ => rfl) h.1.1

def IsParameterUnits (𝔰 : Ideal (S.𝔸 O (n + 1))) (a : Fin n → S.H) : Prop := ∀ j, a j ∈ S.U₀ ∧ S.zetaDifferential (S.kummerClass (a j)) ∉ S.ratios 𝔰 j.castSucc j.succ

theorem exists_isTs_of_isChainPt {𝔰 : Ideal (S.𝔸 O (n + 1))} (c : EisensteinLadder.IsChainPt 𝔰) : ∃ a, IsParameterUnits 𝔰 a := by
  choose a m h using Sheet.exists_isT (BaseChange₃.hypU_of_full c.large.toFull) c.seed
  exact ⟨(a ·.succ), fun j => ⟨m _, (h _).2 _ j.castSucc_lt_succ (c.chain _ _ rfl)⟩⟩

def tail (x : Pt O (S.Tor (n + 1)) R) (j : Fin n) (a : S.H) : R := (x.chr fun i => if j.succ ≤ i then a else 1).1 - 1

open scoped SelmerMatrixPencil
variable [IsLocalRing R] (G : Th.IsGalois S n) {x : Pt O (S.Tor (n + 1)) R} {P : GPt F n A} {f : A →+* R}
include G

theorem exists_model [IsArtinianRing R] (c : EisensteinLadder.IsChainPt x.centre) {x₀ : Pt O _ A} (l : IsLocalHom x₀) (e : x₀.map f = x) (h : IsLocPt b S P)
    (ab : (P.map f).Above x) {a} (ha : IsParameterUnits x.centre a) : ∃ Q, IsFlaggedPoint S x Q ∧ (∀ j, Q.t j = tail x j (a j)) ∧
    ∀ {B : Type} [CommRing B] [IsCNL B] {f : B →+* R} {P : GPt F n B} {x₀ : Pt O _ B}, IsLocalHom x₀ → x₀.map f = x → IsLocPt b S P →
      (P.map f).Above x → EisensteinLadder.IsSymm Q (P.map f) := by
  have co {B : Type} [CommRing B] [Algebra B R] {x₀ : Pt O _ B} (l : IsLocalHom x₀) (e : x₀.map (algebraMap B R) = x) : x.ContOver B :=
    ⟨x₀, l, fun μ => by simp [← e, Pt.map_apply]⟩
  let _ := f.toAlgebra
  have : IsCNL R := {}
  obtain ⟨Q, ab', -, t, fl⟩ := G.carries x (G.fills A x _ c.seed c.chain (co l e) (isFlaggedPoint_map h f) ab).1 c.chain a ha
  obtain ⟨k, hk⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal R).1 ‹_›
  have fl : IsFlaggedPoint S x Q := fl (.id R) k fun μ m => hk.le (Ideal.le_comap_pow x k (Ideal.pow_right_mono c.seed.eis_le k m))
  refine ⟨Q, fl, t, fun {B _ _ f P x₀} l e h ab => ?_⟩
  let _ := f.toAlgebra
  exact EisensteinLadder.isSymm_of_above B c (co l e) (IsFlaggedPoint.extend l (by subst e; exact fl)) (isFlaggedPoint_map h f) ab' ab

theorem tail_dvd [IsNoetherianRing R] (c : EisensteinLadder.IsChainPt x.centre) {x₀ : Pt O _ A} (l : IsLocalHom x₀) (e : x₀.map f = x) (h : IsLocPt b S P)
    (ab : (P.map f).Above x) (j) : ∃ a ∈ S.U, tail x j a ∣ f (P.t j) := by
  obtain ⟨a, ha⟩ := exists_isTs_of_isChainPt c
  refine ⟨a j, (ha j).1.1, Ideal.mem_span_singleton.1 <| mem_of_forall_artinianLocal_mem_map fun C _ _ _ q _ => ?_⟩
  rw [← x.centre_map q] at c ha
  have e' : x₀.map (q.comp f) = x.map q := e ▸ rfl
  obtain ⟨Q, -, t, H⟩ := exists_model G c l e' h (above_local ab q) ha
  obtain ⟨s, _, -, r, -⟩ := H l e' h (above_local ab q)
  rw [show q (f (P.t j)) = _ from r j, t]
  exact Ideal.mul_mem_left _ _ (by simpa [tail] using Ideal.mem_map_of_mem q (Ideal.mem_span_singleton_self (tail x j (a j))))

theorem Tr.transfer [IsArtinianRing R] {y : Pt O (S.Tor (n + 1) × S.LevelClassGroup) R} (c : EisensteinLadder.IsChainPt y.fst.centre) {ρ ρ' : MatRep F.G (Fin (n + 1)) R}
    {y₀ : Pt O _ A} (l : IsLocalHom y₀) (e : y₀.map f = y) (h : IsLocPt b S P) (ab : (P.map f).Above y.fst)
    (hρ : ∀ g, ρ g = (y.snd.chr (S.toCl g)).1 • (P.map f).mat g) {f' : B →+* R} {P' : GPt F n B}
    {y₁ : Pt O _ B} (l' : IsLocalHom y₁) (e' : y₁.map f' = y) (h' : IsLocPt b S P') (ab' : (P'.map f').Above y.fst)
    (hρ' : ∀ g, ρ' g = (y.snd.chr (S.toCl g)).1 • (P'.map f').mat g) (t : Tr f ρ γ) : Tr f' ρ' γ := by
  obtain ⟨a, ha⟩ := exists_isTs_of_isChainPt c
  obtain ⟨Q, fl, -, H⟩ := exists_model G c (x₀ := y₀.fst) (f := f) (local_pull l _) (by rw [← e]; rfl) h ab ha
  let _ := y.toAlgebra
  replace fl : IsFlagged S (Iwasawa O (S.Tor (n + 1) × S.LevelClassGroup)) Q :=
    IsFlaggedPoint.extend (f := y) (φ := (Iwasawa.push O (ContinuousMonoidHom.inl (S.Tor (n + 1)) S.LevelClassGroup)).toRingHom) ⟨(Iwasawa.isLocalHom_push _).1⟩ fl
  let ρ₀ : MatRep F.G (Fin (n + 1)) R := ⟨⟨Q.mat, by simp [GPt.mat, fl.one]⟩, by simp [GPt.mat, fl.mul, toMat_orderMul]⟩
  have r₀ : ρ₀.IsRep (Iwasawa O (S.Tor (n + 1) × S.LevelClassGroup)) S.set :=
    ⟨PComplete.mem_maximalIdeal p (Iwasawa O _), fun i k => (IsCont.const _).mul (fl.cont_y i k), fun g m => show Q.mat g = 1 by simp [GPt.mat, fl.unr g m]⟩
  have cu : IsCont (Iwasawa O (S.Tor (n + 1) × S.LevelClassGroup)) fun g => (Iwasawa.univChar O (S.Tor (n + 1) × S.LevelClassGroup) g).1 := isCont_char_iff.2 fun k => by
    obtain ⟨U, hU⟩ := Iwasawa.adicCont_univChar (S.Tor (n + 1) × S.LevelClassGroup) (maximalIdeal O) (PComplete.mem_maximalIdeal p _) k
    rw [Iwasawa.maximalIdeal_eq]
    exact Filter.mem_of_superset U.mem_nhds_one hU
  have r₁ := r₀.twist_cl (show IsCont _ fun g => (y.snd.chr g).1 from
    ((cu.algebraMap R).comp (Continuous.prodMk_right 1)).congr fun g => by rw [Pt.chr_pull]; rfl)
  have key {B : Type} [CommRing B] [IsCNL B] {f : B →+* R} {P : GPt F n B} {y₀ : Pt O _ B} {ρ : MatRep F.G (Fin (n + 1)) R} (l : IsLocalHom y₀)
      (e : y₀.map f = y) (h : IsLocPt b S P) (ab : (P.map f).Above y.fst) (hρ : ∀ g, ρ g = (y.snd.chr (S.toCl g)).1 • (P.map f).mat g) :
      Tr f ρ γ ↔ Tr y (ρ₀.twist (y.snd.chr.comp S.toCl.toMonoidHom)) γ := by
    obtain ⟨s, u, hu, t, cj⟩ := H (x₀ := y₀.fst) (f := f) (local_pull l _) (by rw [← e]; rfl) h ab
    obtain ⟨U, hU⟩ := (isUnit_iff_isUnit_det _).2 ((Ot.isUnit_iff _).1 hu)
    have sc (g) : SemiconjBy U.1 (ρ g) (ρ₀.twist (y.snd.chr.comp S.toCl.toMonoidHom) g) := by
      show _ * _ = (y.snd.chr (S.toCl g)).1 • toMat Q.t _ * _
      rw [hρ, hU, Matrix.smul_mul, Matrix.mul_smul, ← toMat_orderMul, ← cj, toMat_orderMul]
      congr 2; ext i k
      simp only [GPt.mat, toMat_apply, wt, ← mul_assoc, ← Finset.prod_mul_distrib, t]
      congr 2; ext r; split_ifs <;> ring
    refine Iff.trans ⟨.conj U sc, .conj U⁻¹ fun g => (sc g).units_inv_symm_left⟩ ?_
    subst e; exact tr_extend c.f1 c.large.l1 y₀ r₁
  exact (key l' e' h' ab' hρ').2 ((key l e h ab hρ).1 t)

end ArtinAllFields.EisensteinContinuation₃.CrossingDeformations
