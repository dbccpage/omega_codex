import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.SpotTriples.DeterminantDerivative
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.SpotTriples.LocalTerm
import Gln.ArtinConjecture.AllFields.GaloisPoints.SelmerMatrix
import Gln.ArtinConjecture.AllFields.GaloisPoints.ArrowsWithCharts
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.ZetaChangeOfLevel
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.SelmerDeterminant
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open Matrix ArtinSoluble ArtinSoluble.CA ArtinAllFields ArtinAllFields.Gal ArtinAllFields.Fld IsLocalRing Module

noncomputable section
namespace ArtinAllFieldsProofs.TripleLevelChange
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev}

theorem triple_scale {A : Type} [CommRing A] [IsCNL A] [PComplete p A] {k : Type} [Field k] [Algebra A k] {ρ : MatRep F.G Unit k}
    (hρ : ρ.IsRep A S.set) {b₀ c₀ b c : F.G → Unit → k} {s₀ t₀ s t : F.Prime → Unit → k} {e₀ e : F.G → k}
    (hb₀ : IsArrow A S ρ b₀ s₀ false) (hc₀ : IsArrow A S ρ.dual c₀ t₀ true) (he₀ : Gal.IsCorner A S b₀ c₀ e₀)
    (β γ : k) (x y : Unit → k)
    (eb : ∀ g, b g = β • b₀ g + (ρ g *ᵥ x - x)) (es : ∀ v ∈ S.primes, up v = false → s v = β • s₀ v + x)
    (ec : ∀ g, c g = γ • c₀ g + (ρ.dual g *ᵥ y - y)) (et : ∀ v ∈ S.primes, up v = true → t v = γ • t₀ v + y)
    (he : Gal.IsCorner A S b c e) {a : S.H} (ha : a ∈ S.U) :
    triple S b c s t e a = β * γ * triple S b₀ c₀ s₀ t₀ e₀ a := by
  have h1 : IsArrow A S ρ (fun g => β • b₀ g) (fun v => β • s₀ v) false :=
    ⟨Submodule.smul_mem _ β hb₀.mem, fun v hv u g hg => by simp [hb₀.split v hv u g hg, Matrix.mulVec_smul, smul_sub]⟩
  have h2 : IsArrow A S ρ.dual (fun g => γ • c₀ g) (fun v => γ • t₀ v) true :=
    ⟨Submodule.smul_mem _ γ hc₀.mem, fun v hv u g hg => by simp [hc₀.split v hv u g hg, Matrix.mulVec_smul, smul_sub]⟩
  have h3 : Gal.IsCorner A S (fun g => β • b₀ g) (fun g => γ • c₀ g) (fun g => β * γ * e₀ g) :=
    ⟨fun g h => by simp [he₀.mul, dotProduct]; ring, he₀.cont.const_smul (β * γ), fun g hg => by simp [he₀.unr g hg]⟩
  have hbc : b = (fun g => β • b₀ g + (ρ g *ᵥ x - x)) ∧ c = fun g => γ • c₀ g + (ρ.dual g *ᵥ y - y) := ⟨funext eb, funext ec⟩
  rw [hbc.1, hbc.2] at he ⊢
  rw [triple_congr hρ h1 h2 h3 x y (s₁ := s) (s₁' := t)
    (fun v hv => by cases h : up v <;> simp [es, et, hv, h]) he ha]
  simp only [triple, thetaAt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  cases up v.1 <;> simp [dotProduct] <;> ring

theorem proportional {H k : Type} [Field k] (U : Set H) (f g : H → k)
    (h : ∀ (r : Fin 2 → k) (a : Fin 2 → H), (∀ i, a i ∈ U) → (∑ i, r i * f (a i) = 0 ↔ ∑ i, r i * g (a i) = 0)) :
    ∃ u : k, u ≠ 0 ∧ ∀ a ∈ U, f a = u * g a := by
  by_cases hg : ∀ a ∈ U, g a = 0
  · refine ⟨1, one_ne_zero, fun a ha => ?_⟩
    have := (h ![1, 0] ![a, a] (fun i => by fin_cases i <;> simpa)).2 (by simp [hg a ha])
    simpa [hg a ha] using this
  simp only [not_forall] at hg
  obtain ⟨a, ha, hga⟩ := hg
  have hfa : f a ≠ 0 := fun e => hga <| by
    simpa using (h ![1, 0] ![a, a] (fun i => by fin_cases i <;> simpa)).1 (by simp [e])
  refine ⟨f a / g a, div_ne_zero hfa hga, fun c hc => ?_⟩
  have := (h ![g a, -g c] ![c, a] (fun i => by fin_cases i <;> simpa)).2 (by simp; ring)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  field_simp
  linear_combination this

theorem isLocalHom_ev {n : ℕ} {b : Frame F} (ℓ : F.G →* (Y0 n b S)ˣ) :
    IsLocalHom (S.ev ℓ) := by
  have : CA.IsCNL ℤ_[p] := {}
  have := System.zpFinite S.isLevel
  let π := (Ideal.Quotient.mk (maximalIdeal (Y0 n b S))).comp (S.ev ℓ)
  have hπ : Function.Surjective π := fun c => by
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨a, ha⟩ := Y.exists_int y
    refine ⟨(a : S.Λ), ?_⟩
    rw [RingHom.comp_apply, map_intCast, Ideal.Quotient.eq, maximalIdeal_quotient_eq_map, ← map_intCast (Ideal.Quotient.mk (I0 n b S)), ← map_sub, ← neg_sub, map_neg]
    exact neg_mem (Ideal.mem_map_of_mem _ ha)
  let := Ideal.Quotient.field (maximalIdeal (Y0 n b S))
  have hm : RingHom.ker π = maximalIdeal S.Λ := eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective π hπ)
  refine ⟨fun a ha => ?_⟩
  by_contra hu
  have : a ∈ RingHom.ker π := hm ▸ hu
  exact (Ideal.Quotient.eq_zero_iff_mem.1 this : _ ∈ maximalIdeal (Y0 n b S)) ha

theorem isLocalHom_quot {n : ℕ} {b : Frame F} : IsLocalHom (algebraMap (Y n b S) (Y0 n b S)) := by
  refine ⟨fun a ha => ?_⟩
  by_contra hu
  have : algebraMap (Y n b S) (Y0 n b S) a ∈ maximalIdeal (Y0 n b S) := by
    rw [maximalIdeal_quotient_eq_map]; exact Ideal.mem_map_of_mem _ hu
  exact this ha

theorem finite_residue {n : ℕ} {b : Frame F} (ℓ : F.G →* (Y0 n b S)ˣ) : Finite (ResidueField S.Λ) := by
  have : CA.IsCNL ℤ_[p] := {}
  have := System.zpFinite S.isLevel
  have := isLocalHom_ev ℓ
  have hint : ∀ a : S.Λ, ∃ c : ℤ, a - (c : S.Λ) ∈ maximalIdeal S.Λ := fun a => by
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (S.ev ℓ a)
    obtain ⟨c, hc⟩ := Y.exists_int y
    refine ⟨c, fun hu => ?_⟩
    have h1 : S.ev ℓ (a - (c : S.Λ)) ∈ maximalIdeal (Y0 n b S) := by
      rw [map_sub, map_intCast, ← hy, maximalIdeal_quotient_eq_map, ← map_intCast (Ideal.Quotient.mk (I0 n b S)), ← map_sub]
      exact Ideal.mem_map_of_mem _ hc
    exact h1 (hu.map _)
  have hp : (p : ResidueField S.Λ) = 0 := by
    rw [← map_natCast (residue S.Λ), residue_eq_zero_iff]
    exact (C.isRep_universalChar ℤ_[p] S.isLevel (K := F.K)).p_mem
  have : CharP (ResidueField S.Λ) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 hp
  refine Finite.of_surjective (ZMod.castHom (dvd_refl p) (ResidueField S.Λ)) fun r => ?_
  obtain ⟨a, rfl⟩ := residue_surjective r
  obtain ⟨c, hc⟩ := hint a
  refine ⟨(c : ZMod p), ?_⟩
  rw [map_intCast, ← map_intCast (residue S.Λ), eq_comm, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
  exact hc

theorem mulVec_smul' {A k m m' : Type} [CommRing A] [Field k] [Algebra A k] [Fintype m] (M : Matrix m' m A) (c : k) (x : m → k) :
    mvec M (c • x) = c • mvec M x := by
  ext i
  simp only [mvec, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun l _ => smul_comm _ _ _

variable {n : ℕ} {b : Frame F} {z : Point (Y n b S)}

theorem tripleAt_dzeta (h0 : I0 n b S ≤ z.ker) (ok : Ok n b S) (j : Fin n)
    (hpr : (z.characterRatioPrimes j.castSucc j.succ).IsPrime) (hc : ∀ w ∈ S, ¬ S.Collides (z.characterRatioPrimes j.castSucc j.succ) w) (hk : z.corank j.castSucc j.succ = 1) :
    ∃ u : z.k, u ≠ 0 ∧ ∀ a ∈ S.U, z.pt.tripleAt S j a =
      u * quotientValueHom h0 (S.ev (Y0.chars n b S j.castSucc / Y0.chars n b S j.succ) (S.zetaDifferential (S.kummerClass a))) := by
  classical
  have : CA.IsCNL ℤ_[p] := {}
  have := System.zpFinite S.isLevel
  set i := j.castSucc with hi
  set l := j.succ with hl
  have adj : i.1 + 1 = l.1 ∨ l.1 + 1 = i.1 := .inl (by simp [hi, hl])
  have adj' : l.1 + 1 = i.1 ∨ i.1 + 1 = l.1 := adj.symm
  have hil : i < l := Fin.castSucc_lt_succ
  set ℓ := Y0.chars n b S i / Y0.chars n b S l with hℓ
  set φ : S.Λ →+* z.k := (quotientValueHom h0).comp (S.ev ℓ) with hφ
  have hU : ∀ g : F.G, φ (Iwasawa.of ℤ_[p] (S.toCl g)) = z.pt.ratio i l g := by
    intro g
    show quotientValueHom h0 (S.ev ℓ (Iwasawa.of ℤ_[p] (S.toCl g))) = _
    rw [hℓ, ev_of i l g]
    show quotientValueHom h0 (((Y0.chars n b S i g) * (Y0.chars n b S l g)⁻¹ : (Y0 n b S)ˣ) : Y0 n b S) = _
    rw [Units.val_mul, map_mul, ← map_inv]
    exact congrArg₂ (· * ·) (pointCharacter₂_val h0 i g) (pointCharacter₂_val h0 l g⁻¹)
  have hu := C.isRep_universalChar ℤ_[p] S.isLevel (K := F.K)
  set ρu := MatRep.ofChar (C.universalChar ℤ_[p] F.G S.set) with hρu
  have eu : ∀ g, ρu g () () = Iwasawa.of ℤ_[p] (S.toCl g) := fun g => by simp [hρu, C.universalChar]
  obtain ⟨ρ, hρ, hρ'⟩ := exists_ratioRep h0 i l
  let : Algebra S.Λ z.k := φ.toAlgebra
  let : Algebra (Y0 n b S) z.k := (quotientValueHom h0).toAlgebra
  let : Algebra S.Λ (Y0 n b S) := RingHom.toAlgebra (S.ev ℓ)
  have : IsScalarTower S.Λ (Y0 n b S) z.k := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (Y n b S) (Y0 n b S) z.k := .of_algebraMap_eq fun _ => rfl
  have : IsLocalHom (algebraMap S.Λ (Y0 n b S)) := isLocalHom_ev ℓ
  have : IsLocalHom (algebraMap (Y n b S) (Y0 n b S)) := isLocalHom_quot
  have eρ : ρ = ρu.base z.k := by ext g; simp [ρu, C.universalChar, hρ', ← hU g]; rfl
  subst eρ
  set ρk := ρu.base z.k with hρk
  have hL : ρk.IsRep S.Λ S.set := hu.base z.k
  have hP := S.isLevel.toIsPrimeSet
  have eC : ρk.cocycles S.Λ S.set = ρk.cocycles (Y0 n b S) S.set := (hL.cocycles_extend (Y0 n b S) hP).symm
  have eY : ρk.cocycles (Y n b S) S.set = ρk.cocycles (Y0 n b S) S.set := (hρ.cocycles_extend (Y0 n b S) hP).symm
  have eC' : ρk.dual.cocycles S.Λ S.set = ρk.dual.cocycles (Y0 n b S) S.set := (hL.dual.cocycles_extend (Y0 n b S) hP).symm
  have eY' : ρk.dual.cocycles (Y n b S) S.set = ρk.dual.cocycles (Y0 n b S) S.set := (hρ.dual.cocycles_extend (Y0 n b S) hP).symm
  have h0' : ρk.IsRep (Y0 n b S) S.set :=
    ⟨natCast_mem_maximalIdeal_quotient, fun a c => (hρ.cont a c).extend (IsCont.jacobson_le _), hρ.unr⟩
  have hdual : ∀ g, ρk.dual g () () = z.pt.ratio l i g := fun g => by
    show ρk g⁻¹ () () = _
    rw [hρ', GPt.ratio, GPt.ratio, inv_inv, mul_comm]
  have hmul : ∀ g (x : Unit → z.k), (ρk g *ᵥ x) () = z.pt.ratio i l g * x () := fun g x => by
    simp [Matrix.mulVec, dotProduct, hρ']
  have hmul' : ∀ g (x : Unit → z.k), (ρk.dual g *ᵥ x) () = z.pt.ratio l i g * x () := fun g x => by
    simp [Matrix.mulVec, dotProduct, hdual]
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := entry_mem_arrows h0 adj
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := entry_mem_arrows h0 adj'
  let b₀ : F.G → Unit → z.k := fun g _ => z.pt.entry i l g
  let c₀ : F.G → Unit → z.k := fun g _ => -z.pt.entry l i g
  let s₀ : F.Prime → Unit → z.k := fun v _ => if Wild v then -z.pt.k v i l
    else z.pt.entry i l (frob v) / (z.pt.ratio i l (frob v) - 1)
  let t₀ : F.Prime → Unit → z.k := fun v _ => z.pt.k v l i
  have reg : ∀ v ∈ S.primes, Deep v → z.pt.ratio i l (frob v) - 1 ≠ 0 := fun v hv dv e => by
    refine hc v.place (S.mem_primes.1 hv) ((collides_spots' h0 i l v.place).2 ?_)
    rw [F.prime_place]
    refine collides_of_frob h0 dv ?_
    rw [sub_eq_zero, GPt.ratio] at e
    have := χ_inv h0 l (frob v)
    linear_combination z.pt.χ l (frob v) * e - z.pt.χ i (frob v) * this
  have pw : ∀ v : F.Prime, ¬ Wild v → up v = false := fun v hv => by
    by_contra h
    simp [up] at h
    exact hv (E.P_subset h)
  have hdeep : ∀ v ∈ S.primes, ¬ Wild v → Deep v := fun v hv hw => (ok.deep _ (S.mem_primes.1 hv)).resolve_left hw
  have tup : Function.const F.G () = fun _ => () := rfl
  have hb₀Y : IsArrow (Y n b S) S ρk b₀ s₀ false := by
    refine ⟨⟨fun g h => funext fun _ => ?_, ?_, fun g hg => funext fun _ => c3 g hg⟩, fun v hv hu' g hg => funext fun _ => ?_⟩
    · simpa [b₀, hmul] using c1 g h
    · exact IsCont.pi fun _ => c2
    · show _ = (ρk g *ᵥ s₀ v - s₀ v) ()
      simp only [Pi.sub_apply, hmul, b₀, s₀]
      by_cases hw : Wild v
      · have := c5 v ⟨hw, by simp [hu', not_lt.2 hil.le]⟩ g hg
        simp only [hw, ↓reduceIte, hu', if_true] at this ⊢
        linear_combination this
      · simp only [hw, ↓reduceIte]
        have dv := hdeep v hv hw
        have com : frob v * g = g * frob v := Subtype.ext (dv.commute ⟨frob_mem v, (frob v).2⟩ ⟨hg, g.2⟩).eq
        have e := (c1 (frob v) g).symm.trans ((congrArg (z.pt.entry i l) com).trans (c1 g (frob v)))
        have r := reg v hv dv
        field_simp
        linear_combination e
  have hc₀Y : IsArrow (Y n b S) S ρk.dual c₀ t₀ true := by
    refine ⟨⟨fun g h => funext fun _ => ?_, ?_, fun g hg => funext fun _ => neg_eq_zero.2 (d3 g hg)⟩,
      fun v hv hu' g hg => funext fun _ => ?_⟩
    · have := d1 g h
      simp only [c₀, Pi.add_apply, MatRep.lin_apply, hmul'] at this ⊢
      linear_combination -this
    · exact IsCont.pi fun _ => d2.map (-LinearMap.id)
    · show _ = (ρk.dual g *ᵥ t₀ v - t₀ v) ()
      simp only [Pi.sub_apply, hmul', c₀, t₀]
      have hw : Wild v := by
        by_contra hw
        simp [pw v hw] at hu'
      have := d5 v ⟨hw, by simp [hu', hil]⟩ g hg
      linear_combination -this
  have toL : ∀ {bb : F.G → Unit → z.k} {ss}, IsArrow (Y n b S) S ρk bb ss false → IsArrow S.Λ S ρk bb ss false :=
    fun h => ⟨eC ▸ eY ▸ h.mem, h.split⟩
  have toL' : ∀ {bb : F.G → Unit → z.k} {ss}, IsArrow (Y n b S) S ρk.dual bb ss true → IsArrow S.Λ S ρk.dual bb ss true :=
    fun h => ⟨eC' ▸ eY' ▸ h.mem, h.split⟩
  have hb₀ := toL hb₀Y
  have hc₀ := toL' hc₀Y
  have wS : ∀ v : F.Prime, Wild v → v ∈ S.primes := fun v hv => S.mem_primes.2 (S.isLevel.pPlaces_subset hv)
  have hnw : ∀ v : F.Prime, Deep v → ¬ Wild v := fun v dv hw => dv.1.not_mem_pPlaces hw
  have slope_eq : ∀ (i l : Fin (n + 1)), (∀ v ∈ S.primes, Deep v → z.pt.ratio i l (frob v) - 1 ≠ 0) →
      ∀ (bb : F.G → z.k), (∀ g h, bb (g * h) = bb g + z.pt.ratio i l g * bb h) → (∀ g ∈ inertiaOff F.G S.set, bb g = 0) →
      ∀ w, Deep w → bb (tau w) = GPt.slope b z.pt i l w * bb (frob w) := by
    intro i l reg bb mul unr w dw
    by_cases hw : w ∈ S.primes
    · have com : frob w * tau w = tau w * frob w :=
        Subtype.ext (dw.commute ⟨frob_mem w, (frob w).2⟩ ⟨tau_mem (hnw w dw), (tau w).2⟩).eq
      have e := (mul (frob w) (tau w)).symm.trans ((congrArg bb com).trans (mul (tau w) (frob w)))
      obtain ⟨-, -, -, c, -, -⟩ := cobd_mem_arrows h0 i l
      refine mul_right_cancel₀ (reg w hw dw) ?_
      linear_combination e + (bb (frob w)) * c w dw
    · have η0 : z.pt.η w = 0 := by
        funext a
        show z.f _ = 0
        rw [(isLocPt_universalPoint n b S).η_zero w (fun h => hw (S.mem_primes.2 h.2)), Pi.zero_apply, map_zero]
      rw [GPt.slope, η0]
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      exact unr _ ⟨w.place, fun h => hw (S.mem_primes.2 h), (isTau_tau (hnw w dw)).1.1.1⟩
  have kval : ∀ (v : F.Prime) (a c : Fin (n + 1)), Wild v → Out (up v) a c → (a.1 + 1 = c.1 ∨ c.1 + 1 = a.1) →
      ∀ w : F.Prime, Wild w → up w = up v → v.place ∈ b.A → w.place ∉ b.A → z.pt.k v a c ≠ z.pt.k w a c := by
    intro v a c hv ho had w hw hu' hvA hwA e
    have L := isLocPt_universalPoint n b S
    have ne : a ≠ c := fun h => by subst h; omega
    have m1 : (upt n b S).k v a c ∈ maximalIdeal (Y n b S) := by
      have := L.mem (.k v a c)
      simpa [GPt.coord, Frame.o, ne, hvA] using this
    have m2 : (upt n b S).k w a c - 1 ∈ maximalIdeal (Y n b S) := by
      have := L.mem (.k w a c)
      simpa [GPt.coord, Frame.o, ne, hw, hwA, hu', ho, had] using this
    have m3 : (upt n b S).k v a c - (upt n b S).k w a c ∈ maximalIdeal (Y n b S) := by
      refine le_maximalIdeal ?_ (show _ ∈ RingHom.ker z.f from ?_)
      · exact RingHom.ker_ne_top z.f
      · rw [RingHom.mem_ker, map_sub]; exact sub_eq_zero.2 e
    have := sub_mem (sub_mem m1 m2) m3
    rw [show (upt n b S).k v a c - ((upt n b S).k w a c - 1) - ((upt n b S).k v a c - (upt n b S).k w a c) = 1 by ring] at this
    exact (maximalIdeal.isMaximal (Y n b S)).ne_top ((Ideal.eq_top_iff_one _).2 this)
  have two : ∀ (a c : Fin (n + 1)), (a.1 + 1 = c.1 ∨ c.1 + 1 = a.1) → z.corank a c = 1 → ∀ h ∈ z.arrows a c, ∃ β x : z.k,
      h = β • ((z.pt.entry a c, fun v => -z.pt.k v a c) : (F.G → z.k) × (F.Prime → z.k)) +
        x • ((fun g => z.pt.ratio a c g - 1, fun v => if Wild v ∧ up v = decide (c < a) then (1 : z.k) else 0) : (F.G → z.k) × (F.Prime → z.k)) := by
    intro a c had hcr h hh
    obtain ⟨v, hv, hvu, hvA⟩ := exists_wild ok.base (decide (c < a)) True
    obtain ⟨w, hw, hwu, hwA⟩ := exists_wild ok.base (decide (c < a)) False
    have ne : a.1 ≠ c.1 := by omega
    have ho : Out (up v) a c := by
      rw [hvu]
      by_cases hca : c < a
      · simp [Out, hca]
      · simp only [Out, hca, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact lt_of_le_of_ne (not_lt.1 hca) (fun e => ne (congrArg Fin.val e))
    have hne := kval v a c hv ho had w hw (hwu.trans hvu.symm) (hvA.2 trivial) (fun e => hwA.1 e)
    let A : z.arrows a c := ⟨_, entry_mem_arrows h0 had⟩
    let B : z.arrows a c := ⟨_, cobd_mem_arrows h0 a c⟩
    have ind : LinearIndependent z.k ![A, B] := by
      refine LinearIndependent.pair_iff.2 fun β x e => ?_
      have e1 : β * (-z.pt.k v a c) + x * 1 = 0 := by
        simpa [A, B, hv, hvu] using congrArg (fun y : z.arrows a c => (y : (F.G → z.k) × (F.Prime → z.k)).2 v) e
      have e2 : β * (-z.pt.k w a c) + x * 1 = 0 := by
        simpa [A, B, hw, hwu] using congrArg (fun y : z.arrows a c => (y : (F.G → z.k) × (F.Prime → z.k)).2 w) e
      have hβ : β = 0 := by
        have : β * (z.pt.k w a c - z.pt.k v a c) = 0 := by linear_combination e1 - e2
        exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hne.symm)
      exact ⟨hβ, by simpa [hβ] using e1⟩
    have hr : finrank z.k (z.arrows a c) = 2 := by
      have : finrank z.k (z.arrows a c) - 1 = 1 := hcr
      omega
    have hfd : FiniteDimensional z.k (z.arrows a c) := Module.finite_of_finrank_eq_succ hr
    have hs := ind.span_eq_top_of_card_eq_finrank (by simp [hr])
    have hm : (⟨h, hh⟩ : z.arrows a c) ∈ Submodule.span z.k (Set.range ![A, B]) := hs ▸ Submodule.mem_top
    obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun z.k).1 hm
    refine ⟨q 0, q 1, ?_⟩
    have := congrArg Subtype.val hq
    simpa [Fin.sum_univ_two, A, B] using this.symm
  have one : ∀ (bb : F.G → Unit → z.k) (ss : F.Prime → Unit → z.k), IsArrow S.Λ S ρk bb ss false → ∃ (β : z.k) (x : Unit → z.k), (∀ g, bb g = β • b₀ g + (ρk g *ᵥ x - x)) ∧
      ∀ v ∈ S.primes, up v = false → ss v = β • s₀ v + x := by
    intro bb ss hbs
    obtain ⟨hm, hs⟩ := hbs
    rw [eC, ← eY] at hm
    obtain ⟨m1, m2, m3⟩ := hm
    have mul : ∀ g h, bb (g * h) () = bb g () + z.pt.ratio i l g * bb h () := fun g h => by simp [m1 g h, hmul]
    have mem : ((fun g => bb g (), fun v => if Wild v ∧ up v = false then ss v () else 0) : (F.G → z.k) × (F.Prime → z.k)) ∈ z.arrows i l := by
      refine ⟨mul, m2.map (LinearMap.proj ()), fun g hg => congrFun (m3 g hg) (),
        slope_eq i l reg _ mul (fun g hg => congrFun (m3 g hg) ()), fun v hv g hg => ?_, fun v hv => ?_⟩
      · simp only [not_lt.2 hil.le, decide_false] at hv
        have := congrFun (hs v (wS v hv.1) hv.2 g hg) ()
        simp only [Pi.sub_apply, hmul] at this
        simp only [hv, and_self, ↓reduceIte]
        linear_combination this
      · simp only [not_lt.2 hil.le, decide_false] at hv
        simp [hv]
    obtain ⟨β, x, e⟩ := two i l adj hk _ mem
    refine ⟨β, fun _ => x, fun g => funext fun _ => ?_, fun v hv hu' => funext fun _ => ?_⟩
    · have := congrFun (congrArg Prod.fst e) g
      simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, hmul, b₀] at this ⊢
      linear_combination this
    · by_cases hw : Wild v
      · have := congrFun (congrArg Prod.snd e) v
        simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw, hu', not_lt.2 hil.le, decide_false,
          and_self, ↓reduceIte, s₀, mul_one] at this ⊢
        linear_combination this
      · have dv := hdeep v hv hw
        have e1 := congrFun (congrArg Prod.fst e) (frob v)
        have e2 := congrFun (hs v hv hu' (frob v) (frob_mem v)) ()
        have e3 := div_mul_cancel₀ (z.pt.entry i l (frob v)) (reg v hv dv)
        simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, hmul, hw, ↓reduceIte, s₀] at e1 e2 ⊢
        refine mul_right_cancel₀ (reg v hv dv) ?_
        linear_combination e1 - e2 - β * e3
  have one' : ∀ (cc : F.G → Unit → z.k) (tt : F.Prime → Unit → z.k), IsArrow S.Λ S ρk.dual cc tt true → ∃ (γ : z.k) (y : Unit → z.k), (∀ g, cc g = γ • c₀ g + (ρk.dual g *ᵥ y - y)) ∧
      ∀ v ∈ S.primes, up v = true → tt v = γ • t₀ v + y := by
    intro cc tt hct
    obtain ⟨hm, hs⟩ := hct
    rw [eC', ← eY'] at hm
    obtain ⟨m1, m2, m3⟩ := hm
    have mul : ∀ g h, cc (g * h) () = cc g () + z.pt.ratio l i g * cc h () := fun g h => by rw [m1 g h]; simp only [Pi.add_apply, MatRep.lin_apply, hmul']
    have reg' : ∀ v ∈ S.primes, Deep v → z.pt.ratio l i (frob v) - 1 ≠ 0 := fun v hv dv e => reg v hv dv (by
      have k : z.pt.ratio l i (frob v) * z.pt.ratio i l (frob v) = 1 := by
        simp only [GPt.ratio]
        linear_combination (z.pt.χ i (frob v)⁻¹ * z.pt.χ i (frob v)) * χ_inv h0 l (frob v) + χ_inv h0 i (frob v)
      linear_combination k - z.pt.ratio i l (frob v) * e)
    have mem : ((fun g => cc g (), fun v => if Wild v ∧ up v = true then tt v () else 0) : (F.G → z.k) × (F.Prime → z.k)) ∈ z.arrows l i := by
      refine ⟨mul, m2.map (LinearMap.proj ()), fun g hg => congrFun (m3 g hg) (),
        slope_eq l i reg' _ mul (fun g hg => congrFun (m3 g hg) ()), fun v hv g hg => ?_, fun v hv => ?_⟩
      · simp only [hil, decide_true] at hv
        have := congrFun (hs v (wS v hv.1) hv.2 g hg) ()
        simp only [Pi.sub_apply, hmul'] at this
        simp only [hv, and_self, ↓reduceIte]
        linear_combination this
      · simp only [hil, decide_true] at hv
        simp [hv]
    obtain ⟨γ, y, e⟩ := two l i adj' ((corank_symm h0 ok.deep l i).trans hk) _ mem
    refine ⟨-γ, fun _ => y, fun g => funext fun _ => ?_, fun v hv hu' => funext fun _ => ?_⟩
    · have := congrFun (congrArg Prod.fst e) g
      simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, hmul', c₀] at this ⊢
      linear_combination this
    · have hw : Wild v := by
        by_contra hw
        simp [pw v hw] at hu'
      have := congrFun (congrArg Prod.snd e) v
      simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw, hu', hil, decide_true,
        and_self, ↓reduceIte, t₀, mul_one] at this ⊢
      linear_combination this
  have toY0 : ∀ {bb : F.G → Unit → z.k} {ss}, IsArrow S.Λ S ρk bb ss false → IsArrow (Y0 n b S) S ρk bb ss false :=
    fun h => ⟨eC ▸ h.mem, h.split⟩
  have toY0' : ∀ {bb : F.G → Unit → z.k} {ss}, IsArrow S.Λ S ρk.dual bb ss true → IsArrow (Y0 n b S) S ρk.dual bb ss true :=
    fun h => ⟨eC' ▸ h.mem, h.split⟩
  have L := isLocPt_universalPoint n b S
  have cy : ∀ a c : Fin (n + 1), IsCont (Y n b S) fun g => (z.pt.x g).y a c := fun a c =>
    (L.cont_y a c).map (Algebra.linearMap (Y n b S) z.k)
  have hE : Gal.IsCorner (Y0 n b S) S b₀ c₀ (E0 j z) := by
    refine ⟨fun g h => ?_, IsCont.extend (A := Y n b S) ?_ (IsCont.jacobson_le _), fun g hg => ?_⟩
    · rw [E0_mul j h0]
      simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton, c₀, b₀, hl, hi, entry_inv j h0]
    · refine ((L.cont_e j).map (Algebra.linearMap (Y n b S) z.k)).mul ?_
      simp only [minor_zero]
      exact IsCont.prod _ fun a _ => (cy a a).comp continuous_inv
    · have e : z.pt.x g = 1 := by
        have := congrArg (El.map z.f) (L.unr g hg)
        simpa [Point.pt] using this
      simp [E0, e]
  have hT : ∀ a : S.H, z.pt.tripleAt S j a = triple S b₀ c₀ s₀ t₀ (E0 j z) a := by
    intro a
    refine Finset.sum_congr rfl fun v _ => ?_
    set g := locRep S a v
    by_cases hw : Wild v.1
    · simp only [hw, ↓reduceIte, sub_zero]
      rw [theta_eq j h0]
      simp only [thetaAt, b₀, c₀, s₀, t₀, hw, ↓reduceIte, dotProduct, Finset.univ_unique, Finset.sum_singleton, hl, hi]
    · have k1 : z.pt.k v.1 = 1 := by
        ext a c
        show z.f _ = _
        rw [L.k_tame v.1 hw]
        rcases eq_or_ne a c with rfl | ne
        · simp
        · simp [ne]
      have hx : z.pt.loc v.1 g = z.pt.x g := by rw [GPt.loc, k1, one_unipotentConj]
      have hd' : ((z.pt.x g).y j.succ j.succ)⁻¹ = z.pt.χ j.succ g⁻¹ := inv_eq_of_mul_eq_one_right (χ_inv h0 j.succ g)
      have hm' : (minor 0 j (z.pt.x g).y)⁻¹ = minor 0 j (z.pt.x g⁻¹).y := inv_eq_of_mul_eq_one_right (minor_inv j h0 g)
      simp only [hw, ↓reduceIte, thetaAt, b₀, c₀, s₀, pw v.1 hw, Bool.false_eq_true, dotProduct, Finset.univ_unique,
        Finset.sum_singleton, hx, hl, hi, entry_inv j h0, E0, div_eq_mul_inv, hd', hm']
      ring
  have hp : (p : z.k) = 0 := z_p h0
  have : CharP z.k p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 hp
  have := finite_residue ℓ
  have : PerfectField (ResidueField S.Λ) := PerfectField.ofFinite
  have hF := ok.base.f1
  have hS : S.HasSplitArtinAndInjectiveUnits := BaseChange₃.hypU_of_full ⟨E.P_nonempty.imp fun w h => ⟨h, hF w (E.P_subset h)⟩, E.nonempty_Pbar.imp fun w h => ⟨h, hF w h.1⟩, ok.l1⟩
  obtain ⟨m, B, u₀, P, hdet⟩ := exists_selmerMatrix hu
  obtain ⟨u, s, hab⟩ := exists_arrowsBy hu P
  obtain ⟨x, hx, -⟩ := (hab z.k).2 b₀ s₀ hb₀
  obtain ⟨hBx, hb0, hs0⟩ := hx
  have hx0 : x.1 ≠ 0 := by
    intro e
    obtain ⟨v, hv, hvu, hvA⟩ := exists_wild ok.base false True
    obtain ⟨w, hw, hwu, hwA⟩ := exists_wild ok.base false False
    refine kval v i l hv (by rw [hvu]; simpa [Out] using hil) adj w hw (hwu.trans hvu.symm) (hvA.2 trivial) (fun e => hwA.1 e) ?_
    have a1 := congrFun (hs0 v (wS v hv) hvu) ()
    have a2 := congrFun (hs0 w (wS w hw) hwu) ()
    simp only [e, s₀, hv, hw, ↓reduceIte, Pi.add_apply] at a1 a2
    have z0 : ∀ M : Matrix Unit (Fin m) S.Λ, mvec M (0 : Fin m → z.k) () = 0 := fun M => by simp [mvec]
    rw [z0] at a1 a2
    linear_combination a2 - a1
  have hdim : ∀ y : Fin m → z.k, mvec B y = 0 → ∃ c : z.k, y = c • x.1 := by
    intro y hy
    obtain ⟨β, w, e1, e2⟩ := one _ _ ((hab z.k).1 y hy)
    obtain ⟨q, -, huq⟩ := (hab z.k).2 _ _ ((hab z.k).1 y hy)
    refine ⟨β, ?_⟩
    have k1 := huq (y, 0) ⟨hy, fun g => by simp, fun v _ _ => by simp⟩
    have k2 := huq (β • x.1, β • x.2 + w) ⟨by rw [mulVec_smul', hBx, smul_zero], fun g => by
      rw [e1 g, hb0 g, mulVec_smul', Matrix.mulVec_add,
        Matrix.mulVec_smul, smul_add, smul_sub]
      simp only [hρk, smul_add]
      abel, fun v hv hu' => by
      rw [e2 v hv hu', hs0 v hv hu', mulVec_smul', smul_add]
      abel⟩
    exact (congrArg Prod.fst (k1.trans k2.symm))
  refine proportional (S.U : Set S.H) (fun a => z.pt.tripleAt S j a) (fun a => φ (S.zetaDifferential (S.kummerClass a))) fun r a ha => ?_
  obtain ⟨hd, hdg⟩ := der_mem φ hp r (fun i => S.kummerClass (a i)) (fun i => (BaseChange₃.isKummer_kummerClass_of_hypU hS (ha i)).1)
  set d := fun μ => ∑ i, r i * φ (S.der ((Pt.univ ℤ_[p] S.LevelClassGroup).taylor μ) (S.kummerClass (a i))) with hd'
  have hξ : ∀ g, (ρu g).map d = (∑ i, r i * ((S.kummerClass (a i) g).val : z.k)) • ρk g := fun g => by
    ext ⟨⟩ ⟨⟩
    rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, eu]
    refine (hdg g).trans (congrArg _ ?_)
    rw [hρ', hU]
  have hlift := lifts_iff_triple hu hF ok.l1 hab r a ha hd hξ hBx
  have hz0 : φ S.zeta = 0 := by
    have := hpr
    have := (zeta_spots h0 ok hil hc).1.2 (by rw [show z.corank i l = 1 from hk]; exact Nat.one_pos)
    exact (mem_spots h0).1 this
  have hassoc : ∃ w : S.Λ, IsUnit w ∧ B.det = w * S.zeta := by
    have e1 := (C.selIdeal_eq F.le S.isLevel (RingHom.id S.Λ) ⟨fun _ a => a⟩ (ρ := ρu) fun g => by simp [eu]).2
    rw [hdet] at e1
    obtain ⟨w, hw⟩ := (Fitting.associated_of_span_eq e1).symm
    exact ⟨(w : S.Λ), w.isUnit, by rw [mul_comm]; exact hw.symm⟩
  obtain ⟨w, hwu, hw⟩ := hassoc
  have hdd : d B.det = φ w * d S.zeta := by
    rw [hw, hd.2.1]
    show φ w * d S.zeta + φ S.zeta * d w = _
    rw [hz0, zero_mul, add_zero]
  have key := det_crit hd B hx0 hBx hdim
  rw [hdd, mul_eq_zero, or_iff_right (hwu.map φ).ne_zero, hlift] at key
  refine Iff.trans ?_ key.symm
  simp only [hT]
  constructor
  · intro h0r c t e hca he
    obtain ⟨γ, y, e1, e2⟩ := one' c t hca
    have hb' : ∀ g, mvec (u g) x.1 = (1 : z.k) • b₀ g + (ρk g *ᵥ (-x.2) - -x.2) := fun g => by
      rw [one_smul, hb0 g, Matrix.mulVec_neg]; abel
    have hs' : ∀ v ∈ S.primes, up v = false → mvec (s v) x.1 = (1 : z.k) • s₀ v + -x.2 := fun v hv hu' => by
      rw [one_smul, hs0 v hv hu']; abel
    rw [Finset.sum_congr rfl fun i _ => by rw [triple_scale h0' (toY0 hb₀) (toY0' hc₀) hE 1 γ _ y hb' hs' e1 e2
      ⟨he.mul, he.cont.extend (IsCont.jacobson_le _), he.unr⟩ (ha i)]]
    calc _ = γ * ∑ i, r i * triple S b₀ c₀ s₀ t₀ (E0 j z) (a i) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [h0r, mul_zero]
  · intro h
    have hb' : ∀ g, mvec (u g) x.1 = (1 : z.k) • b₀ g + (ρk g *ᵥ (-x.2) - -x.2) := fun g => by
      rw [one_smul, hb0 g, Matrix.mulVec_neg]; abel
    have hs' : ∀ v ∈ S.primes, up v = false → mvec (s v) x.1 = (1 : z.k) • s₀ v + -x.2 := fun v hv hu' => by
      rw [one_smul, hs0 v hv hu']; abel
    obtain ⟨e, he⟩ := ((hab z.k).1 x.1 hBx).exists_corner hL hc₀ hF ok.l1
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h c₀ t₀ e hc₀ he)
    rw [triple_scale h0' (toY0 hb₀) (toY0' hc₀) hE 1 1 _ 0 hb' hs' (fun g => by simp) (fun v _ _ => by simp)
      ⟨he.mul, he.cont.extend (IsCont.jacobson_le _), he.unr⟩ (ha i), one_mul, one_mul]


end ArtinAllFieldsProofs.TripleLevelChange
