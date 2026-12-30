import Gln.ArtinConjecture.AllFields.PatchedComplexes.TangentVariation.GoodPoints
import Gln.ArtinConjecture.AllFields.PatchedComplexes.TangentVariation.CommutativeAlgebra
import Gln.ArtinConjecture.AllFields.PatchedComplexes.TangentVariation.Torus
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Cyclicity.Curve
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.WildCollision.Reflection
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Continuation.ColonIdeals
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Refinement.Galois
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Cone.LocalCoordinates
namespace ArtinAllFields.CyclicPatchedModules.TangentVariation
open ArtinAllFieldsProofs.SheetExtension
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {O : Type} [CommRing O] [IsCoef p O]
  {Pa : Patched E O} {Th : Theory E O} {j : Fin (n + 1)} {σ : Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H} {v : S.primes} {s : σ.B →+* σ.B} {e : σ.Seed}
  (H : IsReal Pa Th) {a : At Pa σ 𝔤 c}

theorem card_le_height {B : Type} [CommRing B] {P : Ideal B} {h : ℕ} {y : Fin h → B} (co : CoordAt P y) : h ≤ P.height := by
  obtain ⟨_, co⟩ := co
  have := (ConeAux.coord_height co).ge.trans (Ideal.height_mono (le_maximalIdeal co.isFrame.prime.ne_top))
  rw [← IsLocalization.height_under P.primeCompl, Fintype.card_fin] at this
  exact this.trans (Ideal.height_mono fun x m => (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P x).1 m)

theorem 𝔧_le (sm : a.Smooth e) (le : e.𝔢 ≤ 𝔤) : a.𝔧 ≤ maximalIdeal a.R :=
  le_sup_right.trans (sm.eis.trans_le (Ideal.map_le_of_le_comap ((Ideal.comap_mono le).trans a.centre.ge)))

include H

theorem X_eq (sm : a.Smooth e) (hg : σ.eis.Good 𝔤) (le : e.𝔢 ≤ 𝔤)
    (alg : ∀ (m : ℕ) b, e.φ b ∈ e.𝔪 ^ m → MemAt (𝔤.comap σ.π) (RingHom.ker e.φ ⊔ 𝔤.comap σ.π ^ m) b) : a.X (n + 2) = (RingHom.ker e.φ).map a.f := by
  refine le_antisymm (fun x hx => ArtinAllFieldsProofs.ColonsAlongFlatMaps.mem_of_forall_sup le_rfl fun m => ?_) (Ideal.map_le_of_le_comap fun b (h : e.φ b = 0) =>
    Ideal.mem_comap.2 (ArtinAllFieldsProofs.ColonsAlongFlatMaps.mem_of_forall_sup (𝔧_le sm le) fun m => (At.mem_iff H sm m b).1 (h ▸ zero_mem _)))
  obtain ⟨W⟩ := a.exists_word e H
  obtain ⟨Q, hQ, hX⟩ := exists_sat_map a.stalk.flat (a.T₀ (fun _ => true) (n + 2)) a.𝔧 ((bdryAll S O (n + 2)).map (σ.δ.pull (head S (n + 2) _))) (fun M => by
    obtain ⟨I, hI⟩ := exists_T_map H a hg W.here W.defines M
    exact ⟨I ⊔ (tors O _).map σ.δ, by rw [Ideal.map_sup, ← hI, Ideal.map_map, At.T₀, sup_right_comm]; rfl⟩) m
  rw [Ideal.map_map] at hQ hX
  refine Ideal.map_le_of_le_comap (fun q hq => ?_) (hX hx)
  obtain ⟨d, hd, h⟩ := alg m q ((At.mem_iff H sm m q).2 (hQ (Ideal.mem_map_of_mem a.f hq)))
  have := Ideal.mem_map_of_mem a.f h
  rw [map_mul, Ideal.unit_mul_mem_iff_mem _ (not_not.1 fun k => hd (a.centre.le k)), Ideal.map_sup, Ideal.map_pow] at this
  exact sup_le_sup_left (Ideal.pow_right_mono (Ideal.map_le_of_le_comap a.centre.ge) m) _ this

theorem curves (W : a.Word e) (av : ∀ g, S.proj v (c g) = 1) (wild : v.1.place ∈ pPlaces p) {ρ : a.R →+* a.R}
    (hρ : ρ.comp a.pt = movedPointPullback a.pt (S.perm v (.swap j.castSucc j.succ))) (invol : ∀ r, ρ (ρ r) = r) {I P : Ideal a.R} [pr : P.IsPrime]
    (hI : I = (augIdeal O (Set.range (S.coroot v j.castSucc j.succ))).map (base a.pt)) (congr : ∀ r, ρ r - r ∈ I)
    (st : IsStalk p (base a.pt) (residue a.R)) (leT : a.T (fun _ => true) (n + 2) ≤ P) (leI : I ≤ P) (hp : (p : a.R) ∉ P) {b}
    (hb : b ∈ bdryAll S O (n + 2)) (off : base a.pt b ∉ P)
    (ht : v.1.place.locDeg F.G + 1 ≤ (P.map (Ideal.Quotient.mk (a.T (fun _ => true) (n + 2)))).height) (f)
    (hf : f ∈ Pa.fixedOps (.id _) (fun _ => true) (S.perm v (.swap j.castSucc j.succ))) :
    ∃ 𝔠 < P, 𝔠.IsPrime ∧ a.T (fun _ => true) (n + 2) ⊔ (a.T (fun _ => true) (n + 2)).map ρ ≤ 𝔠 ∧ ρ (W.val f) - W.val f ∈ 𝔠 := by
  have one := (a.good _).oneModule H.imports st W.here
  have cm : IsCM (a.R ⧸ a.T (fun _ => true) (n + 2)) := by
    rw [At.T, show head S (n + 2) (n + 2) = .id _ from ContinuousMonoidHom.ext fun _ => funext fun i => dif_pos i.2]
    exact ((a.good _).isCyc H.imports st).cm
  obtain ⟨m, min⟩ := OperatorCalculus.exists_summand one.cuts.1
  obtain ⟨ε, top⟩ := W.defines.top m min
  obtain ⟨y, k, M, br, inter⟩ := H.imports.bruhat (δ := .id _) (𝒮 := .univ) (v := v) (i := j) σ.large.toFull (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ h _ => bdryAll_le_famIdeal h hb) (DFunLike.congr_fun (ArtinAllFieldsProofs.ConjugatedBruhatMaps.perm_perm v _ _))
    (fun m l h => ⟨W.here.letter m l h, fixed_of_through av (W.through m) _ _ h⟩) hρ invol rfl wild rfl (fun x => ⟨_, ArtinAllFieldsProofs.ConjugatedBruhatMaps.perm_swap ..⟩) hI congr m
  have e (𝔞 : Ideal a.R) : 𝔞 ⊔ Ideal.span {0} = 𝔞 := by simp
  rw [Pt.pull_id] at br
  simpa only [e] using CommonCurve.main br ⟨fun _ => ⟨inferInstance, inferInstance⟩, top.above, 
      (Compression₂.isTop_iff top.above).2 ⟨ε, top.surj, fun y => (top.exact y).trans Compression₂.mem_bdy_bot_iff_mem_range.symm⟩, fun i lt => (Compression₂.exactAt_iff i).1 (one.exact m i lt.ne)⟩ cm
    (mt (pr.mem_of_pow_mem k) (pr.mul_notMem hp (pr.mul_notMem off fun h => off ((Submodule.sub_mem_iff_right _ h).1 (leI (congr _))))))
    ht (t := 0) (γ := 1) (by simp [Ann]) (fun z => by rw [e, one_mul]) (by rw [e]; exact sup_le leT leI) (Compression₂.hasVal top ⊥ f) (inter f hf)

theorem tangent (sp : σ.IsReflectionTransition v j.castSucc s) (wild : v.1.place ∈ pPlaces p) (hg : σ.eis.Good 𝔤) (le : e.𝔢 ≤ 𝔤)
    (alg : ∀ (m : ℕ) b, e.φ b ∈ e.𝔪 ^ m → MemAt (𝔤.comap σ.π) (RingHom.ker e.φ ⊔ 𝔤.comap σ.π ^ m) b)
    (mono : ∃ T : σ.B, ∀ b, ∃ P : Polynomial σ.B, P.map s = P ∧ e.φ b = e.φ (P.eval T)) (h : ℕ) (y : Fin h → σ.B) (deg : v.1.place.locDeg F.G < h)
    (ey : ideal y ⊔ (tors O _).map σ.δ = σ.coll v j.castSucc ⊔ (tors O _).map σ.δ) (𝔓 : Ideal σ.B) (_ : 𝔓.IsPrime)
    (le𝔓 : RingHom.ker e.φ ⊔ ideal y ≤ 𝔓) (le𝔤 : 𝔓 ≤ 𝔤.comap σ.π) (hp : (p : σ.B) ∉ 𝔓) (off : σ.Off (n + 2) 𝔓)
    (co : CoordAt (𝔓.map (Ideal.Quotient.mk (RingHom.ker e.φ))) (Ideal.Quotient.mk (RingHom.ker e.φ) ∘ y))
    (gen : ∀ b ∈ 𝔓, MemAt 𝔓 (RingHom.ker e.φ ⊔ ideal y) b) (G) (adm : e.φ G ∈ e.Adm) : EisensteinContinuation₃.Kills e.φ s 𝔓 G := by
  obtain ⟨c, hc, av⟩ := exists_section sp
  obtain ⟨a⟩ := exists_at_good H hc hg
  obtain ⟨W⟩ := a.exists_word e H
  have sm := a.smooth_good H e hg le
  have eX := X_eq H sm hg le alg
  have kX : RingHom.ker e.φ ≤ (a.X (n + 2)).comap a.f := Ideal.le_comap_of_map_le eX.ge
  obtain ⟨P, min, rfl⟩ := exists_above a.stalk.flat (le𝔤.trans a.centre.ge)
  have pr := min.1.1
  have XP : a.X (n + 2) ≤ P := eX.trans_le (Ideal.map_le_of_le_comap (le_sup_left.trans le𝔓))
  have TX : a.T₀ (fun _ => true) (n + 2) ≤ a.X (n + 2) := fun x hx =>
    Submodule.mem_iSup_of_mem 0 (Submodule.mem_colon.2 fun q _ => Ideal.mul_mem_right _ _ hx)
  have tX : (tors O _).map σ.δ ≤ (a.X (n + 2)).comap a.f := Ideal.le_comap_of_map_le ((Ideal.map_map ..).trans_le (le_sup_right.trans TX))
  have cP : σ.coll v j.castSucc ≤ P.comap a.f := le_sup_left.trans (ey ▸ sup_le (le_sup_right.trans le𝔓) (tX.trans (Ideal.comap_mono XP)))
  have IP := Ideal.map_le_of_le_comap cP
  obtain ⟨b, hb, bP⟩ := off_all sp cP off
  have eb : base a.pt = σ.δ.map a.f := by rw [← a.base_eq]; rfl
  have st : IsStalk p (base a.pt) (residue a.R) := eb ▸ { a.stalk with etale := a.stalk.etale.comp σ.stalk.etale, flat := σ.stalk.flat.comp a.stalk.flat }
  have pm : (p : a.R) ∈ maximalIdeal a.R := PComplete.mem_maximalIdeal p _
  have hI : (σ.coll v j.castSucc).map a.f = (augIdeal O (Set.range (S.coroot v j.castSucc j.succ))).map (base a.pt) := by
    rw [coll_eq, Ideal.map_map, eb]; rfl
  obtain ⟨ρ, hρ, invol, congr⟩ := exists_reflection st pm v _ _ hI (ne_top_of_le_ne_top pr.ne_top IP)
  have comm : ∀ b, ρ (a.f b) = a.f (s b) := RingHom.congr_fun (σ.stalk.etale.ext (x := ρ.comp a.f) (y := a.f.comp s) (maximalIdeal _) (Ideal.le_radical pm)
    (by
      change _ = a.f.comp (σ.δ.map s)
      rw [sp.map, ← a.base_eq]; exact congrArg base hρ)
    fun x => le_maximalIdeal pr.ne_top (by simpa using sub_mem (IP (congr (a.f x))) (Ideal.mem_comap.1 (cP (WildCollision.sub_mem_coll sp x)))))
  have ht : v.1.place.locDeg F.G + 1 ≤ (P.map (Ideal.Quotient.mk (a.T (fun _ => true) (n + 2)))).height := by
    refine le_trans ?_ (height_anti (le_sup_left.trans (TX.trans eX.le)) (eX ▸ XP))
    let _ := a.f.toAlgebra
    have : Module.Flat σ.B a.R := a.stalk.flat
    exact le_trans (by exact_mod_cast deg) ((card_le_height co).trans (LevelRefinement.height_comap_le (eX.ge.trans XP)))
  have sat {𝔠 : Ideal a.R} (h : 𝔠.IsPrime) (le : 𝔠 ≤ P) (hT : a.T (fun _ => true) (n + 2) ≤ 𝔠) : a.X (n + 2) ≤ 𝔠 := iSup_le fun m x hx => by
    have : a.f (σ.δ b) ∈ a.bdry (n + 2) := by rw [At.bdry, Sh.head_self]; exact Ideal.mem_map_of_mem (σ.δ.map a.f) hb
    refine (h.mem_or_mem (sup_le hT (Ideal.map_le_of_le_comap ?_) (Submodule.mem_colon.1 hx _ (Ideal.pow_mem_pow this m)))).resolve_right
      fun k => bP (le (h.mem_of_pow_mem m k))
    exact tors_le (h.comap _) (pr.comap (σ.δ.map a.f)) (Ideal.comap_mono le) (by simpa using hp) fun _ k => XP (tX (Ideal.mem_map_of_mem _ k))
  obtain ⟨T, mono⟩ := mono
  let Z := a.X (n + 2) ⊔ (a.X (n + 2)).map ρ
  have IZ : (σ.coll v j.castSucc).map a.f ≤ Ideal.span {a.f (s T - T)} ⊔ Z := Ideal.map_le_of_le_comap (coll_le_of sp fun b =>
    let ⟨_, inv, h⟩ := mono b; principal comm inv (kX ((RingHom.sub_mem_ker_iff _).2 h)))
  have div r : ∃ x, ρ r - r - x * a.f (s T - T) ∈ Z := by
    obtain ⟨x, z, hz, h⟩ := Ideal.mem_span_singleton_sup.1 (IZ (congr r))
    exact ⟨x, by rwa [← h, add_sub_cancel_left]⟩
  have cur f hf : ∃ 𝔠 ≤ P, 𝔠.IsPrime ∧ Z ≤ 𝔠 ∧ a.f (s T - T) ∉ 𝔠 ∧ ρ (W.val f) - W.val f ∈ 𝔠 :=
      (curves H W av wild hρ invol hI congr st (le_sup_left.trans (TX.trans XP)) IP (by simpa using hp) hb (eb ▸ bP) ht f hf).imp fun 𝔠 ⟨lt, h, l, val⟩ => by
    have X𝔠 := sat h lt.le (le_sup_left.trans l)
    have Z𝔠 : Z ≤ 𝔠 := sup_le X𝔠 (Ideal.map_le_of_le_comap (sat (h.comap ρ) (fun x k => (Submodule.sub_mem_iff_right _ (lt.le k)).1 (IP (congr x)))
      (Ideal.le_comap_of_map_le (le_sup_right.trans l))))
    refine ⟨lt.le, h, Z𝔠, fun k => lt.not_ge (min.2 ⟨h, Ideal.map_le_of_le_comap fun x hx => ?_⟩ lt.le), val⟩
    obtain ⟨d, hd, m⟩ := gen x hx
    exact ((h.comap a.f).mem_or_mem (sup_le (kX.trans (Ideal.comap_mono X𝔠)) (le_sup_left.trans (ey.trans_le (sup_le (Ideal.le_comap_of_map_le
      (IZ.trans (sup_le ((Ideal.span_singleton_le_iff_mem _).2 k) Z𝔠))) (tX.trans (Ideal.comap_mono X𝔠))))) m)).resolve_left fun k => hd (lt.le k)
  obtain ⟨r, cont, symm⟩ := W.adm H sm adm
  have near : r - a.f G ∈ a.X (n + 2) := ArtinAllFieldsProofs.ColonsAlongFlatMaps.mem_of_forall_sup (𝔧_le sm le) fun m => by
    obtain ⟨d, hd, b, h₁, h₂⟩ := cont m
    rw [← map_mul, ← map_sub, At.mem_iff H sm] at h₁
    refine (Ideal.unit_mul_mem_iff_mem _ (not_not.1 fun k => hd (a.centre.le k))).1 ?_
    simpa [mul_sub] using sub_mem h₂ h₁
  obtain ⟨z, hz, _, hx, eq⟩ := Submodule.mem_sup.1 <| symm v _ _ ρ hρ (fun x => le_maximalIdeal pr.ne_top (IP (congr x)))
      (Z ⊔ P * .span {a.f (s T - T)}) le_sup_left fun f hf => by
    obtain ⟨𝔠, l, h, Z𝔠, ne, val⟩ := cur f hf
    obtain ⟨x, hx⟩ := div (W.val f)
    exact Submodule.mem_sup.2 ⟨_, hx, _, Ideal.mul_mem_mul (l ((h.mem_or_mem ((Submodule.sub_mem_iff_right _ val).1 (Z𝔠 hx))).resolve_right ne))
      (Ideal.mem_span_singleton_self _), sub_add_cancel ..⟩
  obtain ⟨x, xP, rfl⟩ := Ideal.mem_mul_span_singleton.1 hx
  obtain ⟨𝔠, l, _, Z𝔠, ne, -⟩ := cur _ (.inr ⟨0, fun _ => ⟨fun _ => ⟨⊤, by simp⟩, by ext1; simp⟩, rfl⟩)
  have both {x} (h : x ∈ a.X (n + 2)) : x ∈ 𝔠 ∧ ρ x ∈ 𝔠 := ⟨Z𝔠 (Ideal.mem_sup_left h), Z𝔠 (Ideal.mem_sup_right (Ideal.mem_map_of_mem ρ h))⟩
  refine kills comm l ne (fun r => IP (congr r)) (fun b h => both (kX h)) (fun b => (div _).imp fun _ h => Z𝔠 h) xP ?_
  convert add_mem (Z𝔠 hz) (sub_mem (both near).1 (both near).2) using 1
  rw [map_sub ρ]; linear_combination -eq

end ArtinAllFields.CyclicPatchedModules.TangentVariation
