import Gln.ArtinConjecture.AllFields.GaloisPoints.PointsAndPrimes

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Matrix ArtinSoluble ArtinSoluble.CA ArtinSoluble.MatRep ArtinSoluble.Iwasawa ArtinAllFields ArtinAllFields.Gal ArtinAllFields.Fld ArtinAllFields.BaseChange₃ IsLocalRing Module ArtinAllFieldsProofs.TripleLevelChange

noncomputable section
namespace ArtinAllFieldsProofs.ArbitraryFrameFamilies
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev} {z : Point (Y n b S)} {i l : Fin (n + 1)}

theorem exists_side (F : Fld E) (side : Bool) : ∃ v : F.Prime, Wild v ∧ up v = side := by
  classical
  cases side
  · obtain ⟨s, hs, -⟩ := ArtinAllFields.Fld.exists_degOn_eq (F := F) (E.isPrimeSet_conjugatePlaces (K := F.G) F.le)
    obtain ⟨w, hw⟩ := E.nonempty_Pbar
    have m := (hs (F.prime w).place).1 (by rw [F.prime_place]; exact (hs w).2 hw)
    exact ⟨F.prime w, m.1, by simp [up, m.2]⟩
  · obtain ⟨s, hs, -⟩ := ArtinAllFields.Fld.exists_degOn_eq (F := F) (E.isPrimeSet_P (K := F.G) F.le)
    obtain ⟨w, hw⟩ := E.P_nonempty
    have m := (hs (F.prime w).place).1 (by rw [F.prime_place]; exact (hs w).2 hw)
    exact ⟨F.prime w, E.P_subset m, by simp [up, m]⟩

theorem entry_ne (h0 : I0 n b S ≤ z.ker) (hs : z.pt.Spans) {a c : Fin (n + 1)} (ne : a ≠ c) (x : z.k) :
    ¬ ∀ g, z.pt.entry a c g = x * (z.pt.ratio a c g - 1) := fun e => by
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) z.k →ₗ[z.k] z.k :=
    Matrix.entryLinearMap z.k z.k a c - x • (Matrix.entryLinearMap z.k z.k a a - Matrix.entryLinearMap z.k z.k c c)
  have le : Submodule.span z.k ((fun g => (z.pt.x g).y) '' {g | F.ε g = 1}) ≤ LinearMap.ker L := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨g, -, rfl⟩
    have e1 := e g
    have e2 := χ_inv h0 c g
    simp only [GPt.entry, GPt.ratio] at e1
    simp only [GPt.χ] at e1 e2
    simp only [SetLike.mem_coe, LinearMap.mem_ker, L, LinearMap.sub_apply, LinearMap.smul_apply, Matrix.entryLinearMap_apply, smul_eq_mul]
    linear_combination (z.pt.x g).y c c * e1 - ((z.pt.x g).y a c - x * (z.pt.x g).y a a) * e2
  rw [GPt.Spans] at hs
  have := le (hs ▸ Submodule.mem_top : Matrix.single a c (1 : z.k) ∈ _)
  simp [L, ne, ne.symm] at this

theorem zeta_spots [(z.characterRatioPrimes i l).IsPrime] (h0 : I0 n b S ≤ z.ker) (dp : S.IsDeep) (h : i < l) (hc : ∀ w ∈ S, ¬ S.Collides (z.characterRatioPrimes i l) w) :
    (S.zeta ∈ z.characterRatioPrimes i l ↔ 0 < z.corank i l) ∧ corank S (z.characterRatioPrimes i l) = z.corank i l := by
  classical
  have : CA.IsCNL ℤ_[p] := {}
  have := System.zpFinite S.isLevel
  set 𝔭 := z.characterRatioPrimes i l with h𝔭
  set ℓ := Y0.chars n b S i / Y0.chars n b S l with hℓ
  set j : S.Λ →+* z.k := (quotientValueHom h0).comp (S.ev ℓ) with hj
  have eker : ∀ x, j x = 0 ↔ x ∈ 𝔭 := fun x => (mem_spots h0).symm
  have h𝔭' : 𝔭 = RingHom.ker j := Ideal.ext fun x => ((RingHom.mem_ker).trans (eker x)).symm
  have hU : ∀ g : F.G, j (of ℤ_[p] (S.toCl g)) = z.pt.ratio i l g := by
    intro g
    show quotientValueHom h0 (S.ev ℓ (of ℤ_[p] (S.toCl g))) = _
    rw [hℓ, ev_of i l g]
    show quotientValueHom h0 (((Y0.chars n b S i g) * (Y0.chars n b S l g)⁻¹ : (Y0 n b S)ˣ) : Y0 n b S) = _
    rw [Units.val_mul, map_mul, ← map_inv]
    exact congrArg₂ (· * ·) (pointCharacter₂_val h0 i g) (pointCharacter₂_val h0 l g⁻¹)
  have hZ : IsBalanced E F.K S.set (S.set \ E.P) := .xi F.le S.isLevel
  have hu := C.isRep_universalChar ℤ_[p] S.isLevel (K := F.K)
  set ρu := MatRep.ofChar (C.universalChar ℤ_[p] F.G S.set) with hρu
  obtain ⟨r, D, u, -, P, -⟩ := hu.exists_square hZ
  let f : 𝔭.ResidueField →+* z.k := Ideal.ResidueField.lift 𝔭 j h𝔭'.le (fun x hx => (isUnit_iff_ne_zero.2 fun e => hx ((eker x).1 e)))
  have hf : ∀ x, f (algebraMap S.Λ 𝔭.ResidueField x) = j x := fun x => Ideal.ResidueField.lift_algebraMap ..
  have hκ : (ρu.base 𝔭.ResidueField).IsRep S.Λ S.set := hu.base 𝔭.ResidueField
  have hloc : ∀ v ∈ S.set \ E.P, localInv (ρu.base 𝔭.ResidueField).lin v = ⊥ := fun v hv => C.localInv_eq_bot (by
    have := hc v hv.1
    simp only [Lev.Collides, not_forall] at this
    obtain ⟨g, hg, ne⟩ := this
    refine ⟨g, hg, fun e => ne ?_⟩
    rw [← Ideal.algebraMap_residueField_eq_zero, map_sub, map_one, sub_eq_zero]
    simpa [ρu, C.universalChar] using e)
  have Pκ := Presents.base_symbol P 𝔭.ResidueField
  have hfd : FiniteDimensional 𝔭.ResidueField ((ρu.base 𝔭.ResidueField).SelmerClasses S.Λ S.set (S.set \ E.P)) := by
    have := Selmer.finite_cocycles (E.complex.mono hZ.le) hZ.level hκ
    exact Module.Finite.map _ _
  obtain ⟨k, v, hv⟩ := hZ.isPrimeSet.exists_reps
  have hne := E.nonempty_Pbar.mono hZ.lower
  have eSel : finrank 𝔭.ResidueField ((ρu.base 𝔭.ResidueField).SelmerClasses S.Λ S.set (S.set \ E.P)) =
      finrank 𝔭.ResidueField (LinearMap.ker (matVecLin 𝔭.ResidueField (D.map (algebraMap S.Λ 𝔭.ResidueField)))) := by
    have := Selmer.finite_cocycles (E.complex.mono hZ.le) hZ.level hκ
    have h1 := Selmer.finrank_classes _ (hκ.range_cobd_le (S.set \ E.P))
    have h2 := Selmer.finrank_H1 hZ.stable hne hκ hv (Pκ.equiv 𝔭.ResidueField).finiteDimensional
    rw [show (ρu.base 𝔭.ResidueField).lin.invariants = ⊥ from eq_bot_iff.2 fun x hx => (hloc _ hne.some_mem).le fun g _ => hx g,
      finrank_bot, finrank_fintype_fun_eq_card] at h1
    rw [Finset.sum_eq_zero fun i _ => by rw [hloc _ (hv.mem i), finrank_bot], ← (Pκ.equiv 𝔭.ResidueField).finrank_eq] at h2
    linarith
  obtain ⟨ρ, hρ, hρ'⟩ := exists_ratioRep h0 i l
  have hd : ∀ w ∈ S.primes, Deep w → z.pt.χ i (frob w) ≠ z.pt.χ l (frob w) := fun w hw dw e => by
    refine hc w.place (S.mem_primes.1 hw) ((collides_spots' h0 i l w.place).2 ?_)
    rw [F.prime_place]
    exact collides_of_frob h0 dw e
  have ec := corank_eq_selmerCorank h0 dp h hd ρ hρ'
  let : Algebra S.Λ z.k := j.toAlgebra
  let : Algebra (Y0 n b S) z.k := (quotientValueHom h0).toAlgebra
  let : Algebra S.Λ (Y0 n b S) := RingHom.toAlgebra (S.ev ℓ)
  have : IsScalarTower S.Λ (Y0 n b S) z.k := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (Y n b S) (Y0 n b S) z.k := .of_algebraMap_eq fun _ => rfl
  have : IsLocalHom (algebraMap S.Λ (Y0 n b S)) := by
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
  have : IsLocalHom (algebraMap (Y n b S) (Y0 n b S)) := by
    refine ⟨fun a ha => ?_⟩
    by_contra hu
    have : algebraMap (Y n b S) (Y0 n b S) a ∈ maximalIdeal (Y0 n b S) := by
      rw [maximalIdeal_quotient_eq_map]; exact Ideal.mem_map_of_mem _ hu
    exact this ha
  have eρ : ρ = ρu.base z.k := by
    ext g; simp [ρu, C.universalChar, hρ', ← hU g]; rfl
  have eH : ρ.H1 (Y n b S) S.set (S.set \ E.P) z.k = (ρu.base z.k).H1 S.Λ S.set (S.set \ E.P) z.k := by
    have hr : (ρu.base z.k).IsRep S.Λ S.set := hu.base z.k
    refine Submodule.ext fun c => ?_
    refine ((hρ.isSymbol_extend (Y0 n b S) S.isLevel.toIsPrimeSet hZ.stable).symm.trans ?_)
    rw [eρ]
    exact hr.isSymbol_extend (Y0 n b S) S.isLevel.toIsPrimeSet hZ.stable
  have ek : selmerCorank (Y n b S) S ρ = corank S 𝔭 := by
    rw [corank, eSel, selmerCorank, eH, ← ((Presents.base_symbol P z.k).equiv z.k).finrank_eq, matVecLin_self, matVecLin_self,
      ← finrank_ker_map f (D.map (algebraMap S.Λ 𝔭.ResidueField)), Matrix.map_map]
    have e : f ∘ algebraMap S.Λ 𝔭.ResidueField = algebraMap S.Λ z.k := funext hf
    rw [e]
  refine ⟨?_, ek.symm.trans ec.symm⟩
  rw [ec, ek, corank, Nat.pos_iff_ne_zero, ← hρu, Ne, Submodule.finrank_eq_zero, ← Selmer.selDet_ne_zero_iff F.odd hZ hκ hloc, not_not]
  have e1 := (C.selIdeal_eq F.le S.isLevel (RingHom.id S.Λ) ⟨fun _ a => a⟩ (ρ := ρu.base 𝔭.ResidueField)
    fun g => by simp [ρu, C.universalChar]).2
  rw [← hκ.span_selDet hZ] at e1
  rw [← Ideal.span_singleton_eq_bot, e1, Ideal.span_singleton_eq_bot, RingHom.id_apply, Ideal.algebraMap_residueField_eq_zero]
  rfl


theorem tripleAt_dzeta (h0 : I0 n b S ≤ z.ker) (dp : S.IsDeep) (hF : F.F1) (hS : S.Full) (hs : z.pt.Spans) (j : Fin n)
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
  have hdeep : ∀ v ∈ S.primes, ¬ Wild v → Deep v := fun v hv hw => (dp _ (S.mem_primes.1 hv)).resolve_left hw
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
  have two : ∀ (a c : Fin (n + 1)), (a.1 + 1 = c.1 ∨ c.1 + 1 = a.1) → z.corank a c = 1 → ∀ h ∈ z.arrows a c, ∃ β x : z.k,
      h = β • ((z.pt.entry a c, fun v => -z.pt.k v a c) : (F.G → z.k) × (F.Prime → z.k)) +
        x • ((fun g => z.pt.ratio a c g - 1, fun v => if Wild v ∧ up v = decide (c < a) then (1 : z.k) else 0) : (F.G → z.k) × (F.Prime → z.k)) := by
    intro a c had hcr h hh
    obtain ⟨v, hv, hvu⟩ := exists_side F (decide (c < a))
    have ne : a ≠ c := fun h => by subst h; omega
    let A : z.arrows a c := ⟨_, entry_mem_arrows h0 had⟩
    let B : z.arrows a c := ⟨_, cobd_mem_arrows h0 a c⟩
    have ind : LinearIndependent z.k ![A, B] := by
      refine LinearIndependent.pair_iff.2 fun β x e => ?_
      have hβ : β = 0 := by_contra fun hb => entry_ne h0 hs ne (-x / β) fun g => by
        have e1 : β * z.pt.entry a c g + x * (z.pt.ratio a c g - 1) = 0 := by
          simpa [A, B] using congrFun (congrArg Prod.fst (congrArg Subtype.val e)) g
        field_simp
        linear_combination e1
      have e2 : β * (-z.pt.k v a c) + x * 1 = 0 := by
        simpa [A, B, hv, hvu] using congrFun (congrArg Prod.snd (congrArg Subtype.val e)) v
      exact ⟨hβ, by simpa [hβ] using e2⟩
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
    obtain ⟨γ, y, e⟩ := two l i adj' ((corank_symm h0 dp l i).trans hk) _ mem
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
  have hS' : S.HasSplitArtinAndInjectiveUnits := BaseChange₃.hypU_of_full hS
  have hl1 := hS.l1
  obtain ⟨m, B, u₀, P, hdet⟩ := exists_selmerMatrix hu
  obtain ⟨u, s, hab⟩ := exists_arrowsBy hu P
  obtain ⟨x, hx, -⟩ := (hab z.k).2 b₀ s₀ hb₀
  obtain ⟨hBx, hb0, hs0⟩ := hx
  have hx0 : x.1 ≠ 0 := by
    intro e
    refine entry_ne h0 hs hil.ne (x.2 ()) fun g => ?_
    have a1 := congrFun (hb0 g) ()
    have z0 : ∀ M : Matrix Unit (Fin m) S.Λ, mvec M (0 : Fin m → z.k) () = 0 := fun M => by simp [mvec]
    simp only [e, b₀, Pi.add_apply, Pi.sub_apply, hmul, z0] at a1
    have m2 := hmul g x.2
    simp only [hρk] at m2
    linear_combination a1 + m2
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
  obtain ⟨hd, hdg⟩ := der_mem φ hp r (fun i => S.kummerClass (a i)) (fun i => (BaseChange₃.isKummer_kummerClass_of_hypU hS' (ha i)).1)
  set d := fun μ => ∑ i, r i * φ (S.der ((Pt.univ ℤ_[p] S.LevelClassGroup).taylor μ) (S.kummerClass (a i))) with hd'
  have hξ : ∀ g, (ρu g).map d = (∑ i, r i * ((S.kummerClass (a i) g).val : z.k)) • ρk g := fun g => by
    ext ⟨⟩ ⟨⟩
    rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, eu]
    refine (hdg g).trans (congrArg _ ?_)
    rw [hρ', hU]
  have hlift := lifts_iff_triple hu hF hl1 hab r a ha hd hξ hBx
  have hz0 : φ S.zeta = 0 := by
    have := hpr
    have := (zeta_spots h0 dp hil hc).1.2 (by rw [show z.corank i l = 1 from hk]; exact Nat.one_pos)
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
    obtain ⟨e, he⟩ := ((hab z.k).1 x.1 hBx).exists_corner hL hc₀ hF hl1
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h c₀ t₀ e hc₀ he)
    rw [triple_scale h0' (toY0 hb₀) (toY0' hc₀) hE 1 1 _ 0 hb' hs' (fun g => by simp) (fun v _ _ => by simp)
      ⟨he.mul, he.cont.extend (IsCont.jacobson_le _), he.unr⟩ (ha i), one_mul, one_mul]


theorem isSimple_spots (h0 : I0 n b S ≤ z.ker) (dp : S.IsDeep) (h : i < l) (hc : ∀ w ∈ S, ¬ S.Collides (z.characterRatioPrimes i l) w) :
    (S.zeta ∈ z.characterRatioPrimes i l ↔ 0 < z.corank i l) ∧ (z.corank i l = 1 → IsSimple S (z.characterRatioPrimes i l)) := by
  have := (spots_prime h0 i l).1
  obtain ⟨hz, he⟩ := zeta_spots h0 dp h hc
  exact ⟨hz, fun e => ⟨⟨this, (spots_prime h0 i l).2, hc, hz.2 (e ▸ Nat.one_pos)⟩, (he.trans e).le⟩⟩


theorem zeta'_spots (h0 : I0 n b S ≤ z.ker) (dp : S.IsDeep) (hF : F.F1) (hS : S.Full) (hs : z.pt.Spans) (j : Fin n)
    (h : IsSimple S (z.characterRatioPrimes j.castSucc j.succ)) (hk : z.corank j.castSucc j.succ = 1) : S.zeta' ∈ z.characterRatioPrimes j.castSucc j.succ := by
  obtain ⟨s, hsU, ho, -, hk', -, -⟩ := BaseChange₃.exists_root hS
  obtain ⟨u, hu, e⟩ := tripleAt_dzeta h0 dp hF hS hs j h.prime h.free hk
  have fin : IsOfFinOrder s := orderOf_pos_iff.1 (ho ▸ pow_pos (Fact.out : p.Prime).pos _)
  have t0 : z.pt.tripleAt S j s = 0 := by
    refine tripleAt_tors h0 j fin dp (fun v hv dv hc => h.free v.place (S.mem_primes.1 hv) ?_) fun v dv => ?_
    · exact (collides_spots h0 _).2 (by rw [Fld.prime_place]; exact collides_of_frob h0 dv hc)
    · refine (van_kummerClass_iff_of_hypU (hypU_of_full hS) hsU v).1 fun g hg => ?_
      rw [hk', F.σ_eq_zero_iff]
      have he : eps p (g : _) = 1 := dv.2 ⟨hg, g.2⟩
      simp [he]
  have e0 := (e s hsU).symm.trans t0
  rw [hk'] at e0
  have hm : S.zetaDifferential F.σ ∈ z.characterRatioPrimes j.castSucc j.succ := (mem_spots h0).2 ((mul_eq_zero.1 e0).resolve_left hu)
  exact (dzeta_σ_mem (spots_prime h0 _ _).2).1 hm

end ArtinAllFieldsProofs.ArbitraryFrameFamilies
