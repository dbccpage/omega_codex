import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.RankOne.Main
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.RankOne.Values
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Fam
open Filter
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {K : LimitField p} [B.Over K.toSubgroup] {S : Set (Place p)}
  [Fact (IsLevel K.toSubgroup S)] {𝒞 𝒞' : Coef p} {ν : Ch K} {V : Values B .one} {π : ℕ → Z.Form}

attribute [local instance] ArtinSoluble.L.Fam.FamilyRankOne.cnl
namespace FamilyRankOne
open CharacterCase
variable {a : B.PrimesAboveP K → ℕ} {s : ∀ v, Bool → Fin (a v) → PadicAbsoluteGaloisGroup₂ p} (hs : ∀ v : B.PrimesAboveP K, IsList v.K (s v)) [DecidableEq (B.PrimesAboveP K)]

variable [Algebra ℤ_[p] 𝒞.WW] [C.Mix.Coef p 𝒞.WW]

theorem at_point {P : Places B K} {z t u} (hV : V.IsStd) (hK : CharacterCase.Ground B K) (hπ : IsLim B .one K π (pPlaces p) 𝒞') (one : ∀ m, (π m).IsPadicAvatar B.ι 1)
    (X : Xi₁ B K S 𝒞 ν) (H : P.Holds 𝒞.WW S z t u X.ω) {d} {Δ : P.Form 𝒞.WW S} (hd : P.IsDets (W := 𝒞.WW) (T := S) d) (hΔ : P.IsStrictGaloisForm X.ω Δ)
    (mem : ∀ i, P.emb t i ∈ CharacterCase.half B t) : ∃ (e : (Iwasawa 𝒞.WW (Cl K.toSubgroup S))ˣ) (δ : Chars (Cl K.toSubgroup S) ℂ_[p]), ∀ η, IsOfFinOrder (η / δ) →
      (∀ (v : B.PrimesAboveP K) (σ : Emb p v.K), wt (B.comp v.emb (η.comp (toCl _ S))) σ = if side σ = t then 1 else 0) ∧
      ∃ (f : P.V → PadicAbsoluteGaloisGroup₂ p → PadicAlgCl p) (h : ∀ v, Fin (P.a v) → PadicAbsoluteGaloisGroup₂ p → ℂ_[p]), (∀ v g, (η (toCl _ S (P.loc v g)) : ℂ_[p]) = f v g.1) ∧
        (∀ v i, C.Rec.IsExp (P.F v) z (f v) (P.s v t i) 1 (h v i)) ∧ ∀ (x : ∀ v, Fin (P.a v) → Ultra ℂ_[p]) (c : P.Cond (Ultra ℂ_[p])),
        (∀ v, C.Gal.IsDagger (fun g => algebraMap ℂ_[p] _ (η (toCl _ S (P.loc v g)))) (𝒞.isPoint_ultralimitRing.evHom η ∘ d v)
          (fun i g => algebraMap _ _ (h v i g.1)) fun i => x v i • c v i) → ∀ n y, V.IsVal π t S n (tw ν η) y →
        V.scal t 1 n (η.comp (toCl _ S)) • y = 𝒞.isPoint_ultralimitRing.evHom η e * ((∏ v, ∏ i, x v i) * C.Gal.app (𝒞.isPoint_ultralimitRing.evHom η ∘ Δ) (P.glue c)) := by
  obtain ⟨_, ⟨e, rfl⟩, val⟩ := H d Δ hd hΔ
  obtain ⟨δ, hδ⟩ := hV.exists_val hK hπ one X t
  refine ⟨e, δ, fun η fin => ?_⟩
  obtain ⟨χ, ψ, S', ψ', cr, eχ, eψ, alg, wt, lim⟩ := hδ η fin
  have hS : IsLevel K.toSubgroup S := Fact.out
  obtain ⟨_, ex⟩ := hd.exists_isCharacterMultivector z hK hS cr
  choose h exp _ using ex
  have k1 i : (CharacterCase.half B t).indicator (1 : GQ → ℤ) (P.emb t i) = 1 := Set.indicator_of_mem (mem i) _
  have up g : (C.Mix.up χ g : Ultra ℂ_[p]) = algebraMap ℂ_[p] _ (η (toCl _ S g)) := by rw [eχ]; rfl
  have ee : ⇑(C.Mix.ev S 𝒞.WW χ) = 𝒞.isPoint_ultralimitRing.evHom η := congrArg DFunLike.coe
    (cr.toIsPt.eq_ev hS ⟨𝒞.isPoint_ultralimitRing.evHom η, fun a => ev_algebraMap 𝒞.WW.subtype a η⟩ fun g => (ev_of 𝒞.WW.subtype _ η).trans (up g).symm).symm
  refine ⟨wt, fun v s => χ (Lines.inK _ (B.dec (P.g v) s)), h, fun v g => ?_, fun v i => k1 ⟨v, i⟩ ▸ exp v i, fun x c dg n y hy => ?_⟩
  · dsimp only; rw [eχ, ← P.coe_loc, Lines.inK_coe]
  have l := val χ ψ _ S' ψ' (fun v i => x v i • c v i) cr.toIsPt eψ cr.crit alg (fun v => ⟨h v, exp v, by simpa only [up, ee] using dg v⟩)
    (by rw [map_one]; exact one_ne_zero)
  simp only [u.parallel, Units.val_one, Int.cast_one, one_mul, map_one, div_one, Places.weightFactorialProduct, k1, sub_self, Int.toNat_zero, Nat.factorial_zero,
    Finset.prod_const_one, Nat.cast_one] at l
  rw [(lim n y hy).unique l, ee, ← Fintype.prod_sigma', ← WedgeDagger.app_smul, ← C.Gal.app_mul]
  exact congrArg₂ _ (funext fun _ => map_mul ..) (funext fun _ => Finsupp.mapDomain_smul ..)

theorem agree (hV : V.IsStd) (hK : CharacterCase.Ground B K) (hπ : IsLim B .one K π (pPlaces p) 𝒞') (one : ∀ m, (π m).IsPadicAvatar B.ι 1) (X : Xi₁ B K S 𝒞 ν)
    {𝔈 : Loc.Curve p} {M : ∀ v : B.PrimesAboveP K, Loc.Model 𝔈 v.K} (A : ∀ v, Vec.Vectors (M v) .one) (hA : ∀ (v : B.PrimesAboveP K) t n χ, V.u v.K t 1 n χ = CharacterBoundary.U (A v) t ⟨n, 1, χ⟩)
    {u : Bool → WeightSign B} (H : ∀ t, (places hs).Holds 𝒞.WW S 𝔈.toRoots t (u t) X.ω) (big : ∀ v : B.PrimesAboveP K, Big v.K 𝒞.WW)
    {Θ : Bool → (edge B K S).𝔸 𝒞.WW} {F : Bool → _} (has : ∀ t, Has 𝒞.WW.subtype (Θ t) (F t)) (z : Roots p ℂ_[p])
    (val : ∀ t, (edge B K S).Far fun n δ => V.IsVal π t S n (tw ν ((edge B K S).θ z n * δ)) (F t ((edge B K S).θ z n * δ))) : Agree₁ _ Θ X.val := by
  choose w lw hw using fun v => exists_hom (big v)
  have pt := 𝒞.isPoint_ultralimitRing
  choose b hb loc using fun v : B.PrimesAboveP K => (X.H v).exists_dagger B.seven_le (CharacterCase.CriticalPoints.exists_root (P := places hs) hK v) (A v) (Scal.site B (toCl _ S) v.emb) pt (w v) (hw v)
    X.coe_j (hs v) rfl (B.sign v.emb) (Scal.ell_comp B _ _) z
  refine agree_of_mem_bal (b := ∏ v, b v) (prod_mem fun v _ => hb v) fun t => ?_
  choose d hd e far using fun v => loc v t
  obtain ⟨Δ, hΔ, hΞ⟩ := exists_xi hs X t
  obtain ⟨c, δ, hδ⟩ := at_point hV hK hπ one X (H t) (d := d) hd hΔ fun i =>
    mem_half.2 ((B.side_eq (Base.PrimesAboveP.emb_mem i.1) _).symm.trans ((hs i.1).side t i.2))
  refine ⟨c * ∏ v, e v, ?_⟩
  have l := (Has.prod pt .univ fun v => has_val 𝒞.WW.subtype (x := (edge B K S).ofD _ (b v t)) (Edge.isOver_map _ _ ((hb v).1 t))).mul pt (has t)
  have r := (has_ev (edge B K S) pt (c * ∏ v, e v).1).mul pt hΞ
  rw [Finset.prod_apply, map_prod]
  refine sub_eq_zero.1 ((edge B K S).eq_zero pt z Subtype.val_injective (l.1.sub r.1) δ fun ξ fin => ?_)
  refine ((((Edge.Far.all far).and (val t)).and ((edge B K S).far_of_near z (l.2.and (r.2.and ((edge B K S).val_sub pt l.1 r.1))))).frequently (δ * ξ)).mono ?_
  rintro n ⟨-, ⟨far, val⟩, l, r, sub⟩
  rw [sub, l, r, sub_eq_zero]
  have fin : IsOfFinOrder ((edge B K S).θ z n * (δ * ξ) / δ) := by
    rw [mul_left_comm, mul_div_cancel_left]; exact ((edge B K S).isOfFinOrder_θ z n).mul fin
  clear sub l r
  generalize (edge B K S).θ z n * (δ * ξ) = η at fin far val ⊢
  obtain ⟨wt, f, h, hf, exp, mc⟩ := hδ η fin
  choose x dg ne hx using fun v => far v η rfl (wt v) (f v) (hf v) (h v) (exp v)
  have mc := mc x (fun v i => chainAt 𝒞.WW.subtype ((X.H v).c (resEmb _ (s v (!t) i))) η) dg n _ val
  simp only [Values.scal, show ∀ g, B.comp g (1 : Ch K) = 1 from fun _ => rfl, hA, Algebra.smul_def, map_prod] at mc
  simp only [Units.val_mul, Units.coe_prod, map_mul, map_prod]
  exact cancel (fun v => (map_ne_zero _).2 (ne v)) hx mc

end FamilyRankOne

theorem Values.IsStd.exists_agree (main : ∀ z, CharacterCase.IsStd B z → CharacterCase.CharacterMainConjecture B z)
    (mono : ∀ {𝒞 : Coef p} {E E' : PField p}, CharacterCase.Big E' 𝒞.WW → E ≤ E' → CharacterCase.Big E 𝒞.WW) {Θ : Bool → (edge B K S).𝔸 𝒞.WW} (hV : V.IsStd) (hK : CharacterCase.Ground B K) {hπ : IsLim B .one K π (pPlaces p) 𝒞}
    (one : ∀ m, (π m).IsPadicAvatar B.ι 1) (h : V.IsΘ hπ.forms ν S Θ) (X : Xi₁ B K S 𝒞 ν) :
    ∃ (𝒞' : Coef p) (le : 𝒞 ≤ 𝒞'), Agree₁ _ ((edge B K S).spec (Coef.inclusionUltralimitRing le) ∘ Θ) ((edge B K S).spec (Coef.inclusionUltralimitRing le) ∘ X.val) := by
  classical
  obtain ⟨𝔈, std, ex⟩ := hV.u
  choose M A hA using fun v : B.PrimesAboveP K => ex v.K
  choose a _ s hs using fun v => CharacterCase.CharacterBoundary.exists_list (M v)
  choose E fin u mc using fun t => main _ std K hK (FamilyRankOne.places hs) t X.ω X.branch
  obtain ⟨𝒞', le, big⟩ := 𝒞.exists_big ((⨆ t, E t) ⊔ ⨆ v : B.PrimesAboveP K, v.K)
  obtain ⟨_, _, sm⟩ := Coef.exists_mix B 𝒞'
  obtain ⟨X', e⟩ := X.exists_spec le
  have eω : X'.ω = X.ω := ContinuousMonoidHom.ext fun g => Units.ext (by rw [X.ω_eq, X'.ω_eq, Int.cast_injective ((X.ν_eq g).symm.trans (X'.ν_eq g))])
  obtain ⟨z⟩ : Nonempty (Roots p ℂ_[p]) := inferInstance
  have th := h.out 𝒞.WW.subtype rfl
  let y : Pt p 𝒞.WW := ⟨𝒞', Coef.inclusionUltralimitRing le⟩
  refine ⟨𝒞', le, ?_⟩
  rw [← e]
  exact FamilyRankOne.agree hs hV hK hπ one X' A hA (u := u) (F := fun t => valAt _ 𝒞.WW.subtype (Θ t))
    (fun t => by rw [eω]; exact mc t _ (mono big (le_sup_of_le_left (le_iSup E t))) sm S Fact.out X.unr)
    (fun v => mono big (le_sup_of_le_right (le_iSup (fun v : B.PrimesAboveP K => v.K) v)))
    (fun t => ⟨y.overAt_iff.1 (th t).overAt, (y.valAt_eq (th t).overAt).symm⟩) z fun t => (th t).val.mono fun _ _ _ h => h z

end ArtinSoluble.L.Fam
