import Gln.GaussianModel.ArthurParameters.Ramified.Steinberg.SplitPlace

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change.Steinberg
open NumberField Chevalley Module Filter Topology Norms
open GaussianFoundations.Ideles (Place)
open DoubleCoset (doubleCoset mem_doubleCoset)
open scoped AdeleRing Pointwise
variable {ι n E F : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} (G : Chevalley C n) [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra E F] {v u : Place E} {w u' : Place F} (c : Convenient v w) {θ : Gal(F/E)} {M m : ℕ} {μ : ι → ℤ} {z : ι → (w.adicCompletion F)ˣ}

section
variable {B : Type} [Group B] {I : Subgroup B} {a : B} {x : Fin (m + 1) → B}

variable (I a x) in
def Fits : Prop := (∀ k : Fin m, x k.castSucc ∈ I) ∧ x (.last m) ∈ doubleCoset a I I

theorem mem_double_pi : x ∈ doubleCoset (Pi.mulSingle (Fin.last m) a) (Subgroup.pi .univ fun _ : Fin (m + 1) => I) (Subgroup.pi .univ fun _ : Fin (m + 1) => I) ↔ Fits I a x := by
  simp only [Fits, mem_doubleCoset]
  refine ⟨?_, fun ⟨h, p, hp, q, hq, e⟩ => ⟨Fin.snoc (x ·.castSucc) p, ?_, Fin.snoc 1 q, ?_, funext ?_⟩⟩
  · rintro ⟨p, hp, q, hq, rfl⟩
    exact ⟨fun k => by simpa using I.mul_mem (hp _ trivial) (hq _ trivial), _, hp (.last m) trivial, _, hq (.last m) trivial, by simp⟩
  all_goals simp_all [Subgroup.mem_pi, Fin.forall_fin_succ']

theorem Fits.twistedNorm (h : Fits I a x) : twistedNorm (fun x k => x (k + 1)) x (m + 1) 0 ∈ doubleCoset a I I := by
  refine Fin.reverseInduction (motive := fun k => Change.twistedNorm (fun x k => x (k + 1)) x (m - k + 1) k ∈ doubleCoset a I I) (by simpa [Change.twistedNorm] using h.2) (fun k ih => ?_) 0
  rw [show m - k.castSucc = m - k.succ + 1 by simp; omega, Change.twistedNorm]
  simpa using mul_mem_double (h.1 k) ih (one_mem I)

theorem fits_twisted {y} : Fits I a (x * Pi.mulSingle (Fin.last m) y * (fun k => x (k + 1))⁻¹) ↔ ∃ g, (∀ k, x k * g⁻¹ ∈ I) ∧ g * y * g⁻¹ ∈ doubleCoset a I I := by
  refine ⟨fun ⟨p, q⟩ => ?_, fun ⟨g, p, q⟩ => ⟨fun k => by simpa [mul_assoc] using mul_mem (p k.castSucc) (inv_mem (p k.succ)),
    by simpa [mul_assoc] using mul_mem_double (p (.last m)) q (inv_mem (p 0))⟩⟩
  have this (k) : x k * (x 0)⁻¹ ∈ I := by
    induction k using Fin.induction with
    | zero => simp
    | succ k ih => simpa [mul_assoc] using mul_mem (inv_mem (p k)) ih
  exact ⟨_, this, by simpa [mul_assoc] using mul_mem_double (inv_mem (this (.last m))) q (one_mem I)⟩

end

local notation "J" => extend G E F
local notation "Θ" => twist G θ
local notation "ϑ" => Chevalley.mapPoints G (adeleMap (θ : F →+* F))
local notation "D" => doubleCoset (Chevalley.place v G (toral G (Convenient.norm c ∘ z))) (level G v M) (level G v M)
local notation "D'" => doubleCoset (Chevalley.place w G (toral G z)) (level G w M) (level G w M)

variable (θ M) in
def Roots (o : Finset (Place F)) (x γ : G.points 𝔸[F]) : Prop := ∀ {t}, off G o t = t → Commute t γ → x * ϑ t * x⁻¹ = t → t ∈ Norms.principal G F M →
  ∃ s, off G o s = s ∧ Commute s γ ∧ twistedNorm (x * ϑ · * x⁻¹) s (finrank E F) = t ∧ ∀ g, g * t * g⁻¹ ∈ Norms.principal G F M → g * s * g⁻¹ ∈ Norms.principal G F M

variable {G}

section
variable (h : Data G θ M μ z) (big : Large G (finrank E F)) (S : Splitting G θ m) {y : G.Space F} {o : Finset (Place F)}
include h

include big in
theorem roots_off (comm : ∀ g, off G o (ϑ g) = ϑ (off G o g)) {x γ} (loop : γ • y = y) (split : IsSplit G (localMap _ (c.below_aut θ)) (G.component w γ))
    (fix : x * ϑ γ * x⁻¹ = γ) : Roots G θ M o (off G o x) (off G o γ) := fun {t} ot p q m => by
  obtain ⟨Ω, _, _, _, ⟨f⟩⟩ := exists_frame h.good big loop _ split
  obtain ⟨s, p, q, r⟩ := f.exists_root big (t := t) fix (Commute.symm (mul_inv_eq_iff_eq_mul.1 (by simpa [ot, p.symm.mul_inv_cancel] using conj_off G o γ t)))
    (by simpa [comm, ot, q] using conj_off G o x (ϑ t)) m
  exact ⟨_, off_off G o s, p.map _, (map_twistedNorm (off G o) (by simp [comm]) ..).symm.trans ((congrArg _ q).trans ot), fun g m => conj_off G o g s ▸ off_mem (r g m)⟩

theorem exists_root_off {x} (out : w ∉ o) (mem : x ∈ D) (ox : off G o (J x) = J x) (roots : Roots G θ M o 1 (J x)) : ∃ δ, off G o δ = δ ∧ twistedNorm Θ δ (finrank E F) = J x ∧
    S.toMulEquiv (toReal G F δ) = Pi.mulSingle (Fin.last m) (toReal G E x) ∧ ∀ g', g' * δ * (Θ g')⁻¹ ∈ D' ↔ ∃ g, g' * (J g)⁻¹ ∈ level G w M ∧ g * x * g⁻¹ ∈ D := by
  have up {g} : away G w (J g) ∈ principal G F M ↔ away G v g ∈ principal G E M := by rw [away_extend c, extend, map_mem_principal]
  have conj (g x) : twistedNorm Θ (g * x * (Θ g)⁻¹) (finrank E F) = g * twistedNorm Θ x (finrank E F) * g⁻¹ := by
    rw [Change.twistedNorm_conj, twist, iterate_mapPoints_eq G h.good.iterate]
  have an := map_twistedNorm (away G w) (away_twist c (θ := θ))
  rw [mem_double] at mem
  obtain ⟨s, os, -, ns, sub⟩ := roots (t := away G w (J x)) (by rw [off_away, ox]) (ext_away w (by simp) (by simp) (by simp))
    (by simp [← twist.eq_def, away_extend c]) (up.2 mem.1)
  simp only [one_mul, inv_one, mul_one] at ns
  obtain ⟨d, nd, support⟩ := h.exists_lift c mem.2
  obtain ⟨δ, real, rfl, rest⟩ := exists_mix G w s (S.toMulEquiv.symm (Pi.mulSingle (Fin.last m) (toReal G E x))) d
  rw [S.toMulEquiv.eq_symm_apply] at real
  have norm : twistedNorm Θ δ (finrank E F) = J x := by
    refine ext_away w (S.toMulEquiv.injective ?_) (by rw [map_twistedNorm (G.component w) (component_twist c (θ := θ)), nd, component_extend c]) ?_
    · refine (map_twistedNorm (S.toMulEquiv.toMonoidHom.comp (toReal G F)) (θ' := fun x k => x (k + 1)) (fun g => funext (S.twist g)) ..).trans ?_
      rw [S.degree, funext (S.extend x), ← twistedNorm_last (toReal G E x), ← real]; rfl
    · rw [an, rest, ← an]; exact (congrArg _ ns).trans (away_away ..)
  replace sub (g) (m : away G w (g * J x * g⁻¹) ∈ principal G F M) : away G w (g * δ * g⁻¹) ∈ principal G F M := by
    simp only [map_mul, map_inv, rest] at m ⊢
    simpa using away_mem w (sub _ m)
  refine ⟨δ, ext_away w (by simp) (by simp [out]) (by rw [← off_away, rest, off_away, os]), norm, real, fun g' => ?_⟩
  simp only [mem_double, mem_level, ← up, map_mul (G.component _), map_inv (G.component _), map_mul J, map_inv J, component_twist c, component_extend c, support]
  refine ⟨fun ⟨m, a, ma, mD⟩ => ?_, fun ⟨g, ⟨p, q⟩, r, s⟩ => ⟨?_, _, q, s⟩⟩
  · have mx := twistedNorm_mem (θ := Θ) (fun _ => (map_mem_principal _).2) m (finrank E F)
    rw [← an, conj, norm] at mx
    obtain ⟨k, mk, fix : _ * Θ k = k⟩ := h.good.exists_fixed (G := G) (c := away G w (g' * 1 * (Θ g')⁻¹))
      (by simpa [mul_assoc] using mul_mem (inv_mem (sub _ mx)) m) ((an ..).symm.trans (by rw [conj]; simp))
    obtain ⟨b, p, q, r⟩ := exists_mix G w (k⁻¹ * g') 1 (G.mapPoints (localMap _ c.below_eq) a)
    obtain ⟨g, rfl⟩ := exists_extend G θ c.prime h.ne (g := b) <| ext_away w (by simp [twist, toReal_map, p]) (by rw [component_twist c, q, aut_up G c]) <| by
      rw [away_twist c, r, ← away_twist c]
      simpa [mul_assoc] using congr(away G w (g'⁻¹ * $fix)⁻¹)
    rw [component_extend c, (mapPoints_injective (localMap _ c.below_eq).injective).eq_iff] at q
    replace mk := away_mem w mk
    exact ⟨g, ⟨by simpa [r] using mk, q ▸ ma⟩, by simpa [r, mul_assoc] using mul_mem (mul_mem (inv_mem mk) mx) mk, q ▸ mD⟩
  · have : Θ _ ∈ _ := (map_mem_principal _).2 p
    rw [← away_twist c] at this
    simpa [mul_assoc] using mul_mem (mul_mem p (sub _ r)) (inv_mem this)

include S in
theorem exists_loop_off {x} (mem : x ∈ D') (ox : off G o (twistedNorm Θ x (finrank E F)) = twistedNorm Θ x (finrank E F)) (roots : Roots G θ M o x (twistedNorm Θ x (finrank E F))) :
    ∃ g, ∃ a ∈ D, g * twistedNorm Θ x (finrank E F) * g⁻¹ = J a := by
  have an := map_twistedNorm (away G w) (away_twist c (θ := θ))
  rw [mem_double] at mem
  obtain ⟨a, b, mb, e⟩ := h.exists_norm c mem.2
  have mγ := twistedNorm_mem (θ := Θ) (fun _ => (map_mem_principal _).2) mem.1 (finrank E F)
  have semi := twistedNorm_semiconj Θ (iterate_mapPoints_eq G h.good.iterate x)
  rw [← an] at mγ
  rw [← map_twistedNorm (G.component w) (component_twist c (θ := θ))] at e
  generalize norm : twistedNorm Θ x (finrank E F) = γ at *
  obtain ⟨s, -, comm, ns, sub⟩ := roots (t := (away G w γ)⁻¹) (by rw [map_inv, off_away, ox]) (ext_away w (by simp) (by simp) (by simp))
    (by rw [← twist, map_inv, ← away_twist c]
        exact ext_away w (by simp) (by simp) (by simpa [mul_assoc] using congr(away G w ($semi * x⁻¹)⁻¹))) (inv_mem mγ)
  obtain ⟨k, mk, fix : _ * Θ k = k⟩ := h.good.exists_fixed (G := G) (c := away G w (s * x))
    (by simpa using mul_mem (away_mem w (sub 1 (by simpa))) mem.1) ((an ..).symm.trans (by rw [twistedNorm_mul, norm, twist, ns]; simp))
  obtain ⟨r, const⟩ := exists_const (x := S.toMulEquiv (toReal G F x)) (y := S.toMulEquiv (toReal G F γ)) fun k => by
    simpa [S.twist] using congr(S.toMulEquiv (toReal G F $semi) k)
  obtain ⟨g, p, rfl, q⟩ := exists_mix G w k⁻¹ (S.toMulEquiv.symm r) a
  rw [← map_inv, ← map_mul, ← map_mul] at e
  replace const : S.toMulEquiv (toReal G F (g * γ * g⁻¹)) = _ := .trans (by simp [p]) const
  obtain ⟨a, ea⟩ := exists_extend G θ c.prime h.ne (g := g * γ * g⁻¹) <| ext_away w (S.toMulEquiv.injective (funext fun k => by rw [S.twist, const]))
    (by rw [component_twist c, e, aut_up G c]) <| by
      have p : away G w (Θ g) = away G w (g * s * x) := by rw [away_twist c, q, ← away_twist c, map_inv, eq_inv_mul_of_mul_eq fix]; simp [q, mul_assoc]
      simpa [p, eq_inv_mul_of_mul_eq semi, mul_assoc] using congr(away G w (g * $(comm.mul_inv_cancel) * g⁻¹))
  refine ⟨g, a, mem_double.2 ⟨(map_mem_principal (algebraMap E F)).1 ?_, ?_⟩, ea.symm⟩
  · rw [← extend, ← away_extend c, ea]
    simpa [q] using away_mem w (mul_mem (mul_mem (inv_mem mk) mγ) mk)
  · rw [← ea, component_extend c] at e
    rwa [mapPoints_injective (localMap _ c.below_eq).injective e]

variable {b : below (algebraMap E F) u' = u} (X : Spread G m θ b) (ne : v ≠ u)

set_option maxHeartbeats 800000 in
include big ne in
theorem exists_matching (a) : ∃ Y : Matching J Θ (spin G θ) (level₂ G M w X.s) (doubleCoset (G.place v (toral G (c.norm ∘ z)) * G.place u a) (level₂ G M v {u}) (level₂ G M v {u}))
    (doubleCoset (G.place w (toral G z) * G.place u' (G.mapPoints (localMap _ b) a)) (level₂ G M w X.s) (level₂ G M w X.s)), ∀ k,
    S.toMulEquiv (toReal G F (Y.δ k)) = Pi.mulSingle (Fin.last m) (toReal G E (Y.h k)) ∧ SameFlat G (J (Y.h k)) (Y.ω k) (Y.ω' k) := by
  have order : ∀ g, (Θ)^[finrank E F] g = g := iterate_mapPoints_eq G h.good.iterate
  have out : w ∉ X.s := fun m => ne (c.below_eq.symm.trans (X.mem.1 m))
  have oJ (g) : off G X.s (J g) = J (off G {u} g) := off_map (by simp [X.mem]) g
  have oN := map_twistedNorm (off G X.s) X.off_twist
  have sN := map_twistedNorm X.map (θ' := fun x k => x (k + 1)) X.twist
  have oD {g} (m : g ∈ D) : off G {u} g ∈ D := by simpa [ne] using map_mem_double (off G {u}) off_mem_level m
  have lev (g) : g ∈ level₂ G M w X.s ↔ off G X.s g ∈ level G w M ∧ ∀ k, X.map g k ∈ radical G u := by rw [mem_level₂, X.radical]
  have mem {g} : g ∈ doubleCoset (G.place v (toral G (c.norm ∘ z)) * G.place u a) (level₂ G M v {u}) (level₂ G M v {u}) ↔
      off G {u} g ∈ D ∧ G.component u g ∈ doubleCoset a (radical G u) (radical G u) :=
    ((factors_place G u).mem_double (L₀ := level G v M) (I := radical G u) off_mem_level (by simp [mem_level₂])).trans (by simp [ne, component_place_ne, ne.symm])
  have mem' {g} : g ∈ doubleCoset (G.place w (toral G z) * G.place u' (G.mapPoints (localMap _ b) a)) (level₂ G M w X.s) (level₂ G M w X.s) ↔
      off G X.s g ∈ D' ∧ Fits (radical G u) a (X.map g) := by
    rw [X.factors.mem_double (L₀ := level G w M) (I := .pi .univ fun _ => radical G u) off_mem_level (by simp [lev, Subgroup.mem_pi]), ← mem_double_pi, map_mul X.map, X.place,
      show X.map (G.place w (toral G z)) = 1 by simpa [out] using X.factors.kill (G.place w _)]
    simp [out, X.mem.2 b]
  have split {x} (m : off G {u} x ∈ D) : IsSplit G (localMap _ (c.below_aut θ)) (G.component w (J x)) :=
    h.isSplit c (mem_double.1 m).2 (g := 1) (by simp [component_extend c, ne])
  refine (Norms.exists_matching (isClosedEmbedding_extend G).injective (fun g => ⟨exists_extend G θ c.prime h.ne, fun ⟨_, e⟩ => e ▸ twist_extend ..⟩) order
    (QuotientGroup.forall_mk.2 fun g => ?_) (spin_smul G θ) (fun γ y t => t.1.1 ∈ Algebra.adjoin 𝔸[F] {γ.1.1} ∧ ∃ Z, IsCompact Z ∧ ∀ k : ℤ, t ^ k • y ∈ Z)
    (fun x δ => S.toMulEquiv (toReal G F δ) = Pi.mulSingle (Fin.last m) (toReal G E x)) (fun x m y loop => ?_) (fun x hx y loop => ?_)
    fun x hx y loop => ?_).imp fun X p k => ⟨(p k).1, X.loop k, (p k).2⟩
  · exact (Function.Semiconj.iterate_right (f := QuotientGroup.mk) (ga := Θ) (gb := spin G θ) (fun _ => rfl) _ g).symm.trans (congrArg _ (order g))
  · obtain ⟨Ω, _, _, _, ⟨f⟩⟩ := exists_frame h.good big loop _ (split (mem.1 m).1)
    exact f.toral (twist_extend G θ x)
  · obtain ⟨d, od, norm, real, support⟩ := exists_root_off c h S out (mem.1 hx).1 (by simp [oJ])
      (by rw [← oJ, ← (off G X.s).map_one]; exact roots_off c h big X.off_twist loop (split (mem.1 hx).1) (by simp [← twist.eq_def]))
    obtain ⟨δ, p, q⟩ := X.factors.mix d (Pi.mulSingle (Fin.last m) (G.component u x))
    rw [od] at p
    refine ⟨δ, X.factors.ext (by rw [oN, p, norm, oJ]) (by rw [sN, q, S.degree, twistedNorm_last, X.extend]), by simpa [← p] using real, fun g' => ?_⟩
    simp only [mem, mem', lev]
    simp only [map_mul, map_inv, p, q, X.off_twist, X.twist, X.extend, oJ, support, fits_twisted]
    refine ⟨fun ⟨⟨g, r, s⟩, k, t⟩ => ?_, fun ⟨g, r, s⟩ => ⟨⟨_, r.1, s.1⟩, _, r.2, s.2⟩⟩
    obtain ⟨l, e, rfl⟩ := (factors_place G u).mix g k
    exact ⟨l, ⟨by simpa [e, oJ] using off_mem_level (s := X.s) r, t.1⟩, by simpa [e] using oD s, t.2⟩
  · obtain ⟨p, q⟩ := mem'.1 hx
    obtain ⟨k, _, mk, e⟩ := h.exists_norm c (mem_double.1 p).2
    rw [component_off, ite_eq_right out, ← map_twistedNorm (G.component w) (component_twist c (θ := θ))] at e
    have semi := twistedNorm_semiconj Θ (order x)
    obtain ⟨g, t, mt, e⟩ := exists_loop_off c h S (o := X.s) p (by rw [oN, off_off])
      (by rw [← oN]; exact roots_off c h big X.off_twist loop (h.isSplit c mk (e ▸ SemiconjBy.conj_mk k _).inv_symm_left) (mul_inv_eq_of_eq_mul semi))
    obtain ⟨r, const⟩ := Norms.exists_const (x := X.map x) (y := X.map (twistedNorm Θ x (finrank E F))) fun k => by simpa [X.twist] using congr(X.map $semi k)
    obtain ⟨⟨g', og, rfl⟩, t', ot, ct⟩ := And.intro (X.factors.mix g r) ((factors_place G u).mix t (X.map (twistedNorm Θ x (finrank E F)) 0))
    exact ⟨g', t', mem.2 ⟨ot ▸ oD mt, by rw [ct, sN, S.degree]; exact q.twistedNorm⟩,
      X.factors.ext (by simpa [og, oN, oJ, ot] using congr(off G X.s $e)) (by simpa [X.extend, ct] using const)⟩

end

variable (G) in
structure Lifts₂ (S : Splitting G θ m) (b : below (algebraMap E F) u' = u) (L : Subgroup (G.points 𝔸[E])) (L' : Subgroup (G.points 𝔸[F])) : Prop where
  level : IsLevel G v L
  level' : IsLevel G w L'
  second : IsLevel G u L
  second' : IsLevel G u' L'
  ne : v ≠ u
  onto : Function.Surjective (G.mapPoints (localMap _ b))
  mem (g) : J g ∈ L' ↔ g ∈ L
  matching (y μ) (z : ι → (w.adicCompletion F)ˣ) : Contracts C μ → (∀ a b, G.wt a ⬝ᵥ μ = G.wt b ⬝ᵥ μ → G.wt a = G.wt b) →
    (∀ i, Valued.v (z i).1 = WithZero.exp (-μ i)) →
    letI a := G.place v (toral G (c.norm ∘ z)) * G.place u y
    letI a' := G.place w (toral G z) * G.place u' (G.mapPoints (localMap _ b) y)
    (ConjAct.toConjAct a • L).relIndex L = (ConjAct.toConjAct a' • L').relIndex L' ∧
    ∃ M : Matching J Θ (spin G θ) L' (doubleCoset a L L) (doubleCoset a' L' L'), ∀ k,
      S.toMulEquiv (toReal G F (M.δ k)) = Pi.mulSingle (Fin.last m) (toReal G E (M.h k)) ∧ SameFlat G (J (M.h k)) (M.ω k) (M.ω' k)

variable {c} in
theorem Lifts₂.toLifts {S : Splitting G θ m} {b : below (algebraMap E F) u' = u} {L L'} (h : Lifts₂ G c S b L L') : Lifts G c S L L' :=
  ⟨h.level, h.level', h.mem, fun μ z => by have := h.matching 1 μ z; rwa [map_one, map_one, map_one, mul_one, mul_one] at this⟩

theorem exists_lifts₂ (big : Large G (finrank E F)) (S : Splitting G θ m) (pos : M ≠ 0) (good : Good (θ : F →+* F) (finrank E F) M)
    (b : below (algebraMap E F) u' = u) (moved : θ • u'.asIdeal ≠ u'.asIdeal) : ∃ L', Lifts₂ G c S b (level₂ G M v {u}) L' := by
  obtain ⟨X⟩ := exists_spread G b S.degree c.prime moved
  have ne : v ≠ u := by
    rintro rfl
    have := c.galois
    have := c.liesOver
    have : u'.asIdeal.LiesOver v.asIdeal := ⟨congr($(b).asIdeal).symm⟩
    obtain ⟨σ, e⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal w.asIdeal u'.asIdeal Gal(F/E)
    exact moved (by rw [← e, c.fixed, c.fixed])
  refine ⟨level₂ G M w X.s, isLevel₂ pos (.inr rfl), isLevel₂ pos (.inr rfl), isLevel₂ pos (by simp), isLevel₂ pos (.inl (X.mem.2 b)), ne, X.onto, fun g => ?_,
    fun y μ z contracts sep order => ?_⟩
  · rw [mem_level₂, mem_level₂, X.radical, X.extend, extend, off_map (s := {u}) (by simp [X.mem]), ← extend, extend_mem_level c]; simp
  have h : Data G θ M μ z := ⟨by rintro rfl; simp at moved, good, contracts, sep, order⟩
  refine ⟨?_, exists_matching c h big S X ne y⟩
  rw [relIndex_level₂ (by simpa) (by simp) pos, relIndex_level₂ (fun m => ne (c.below_eq.symm.trans (X.mem.1 m))) (X.mem.2 b) pos, h.relIndex c]
  nth_rw 2 [← Subgroup.map_comap_eq_self_of_surjective X.onto (radical G _)]
  rw [← Subgroup.relIndex_comap]
  congr 2 <;> ext g
  · simp only [Subgroup.mem_comap, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_mem_radical b]; simp [ConjAct.smul_def]
  · exact (map_mem_radical b).symm

end ArthurParameters.Change.Steinberg
