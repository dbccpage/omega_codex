import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Chart.RationalTransfer
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Chart.Points

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier
open Matrix Cartan Word Chevalley Ground
open scoped MatrixGroups LaurentSeries PowerSeries
variable {ι n R T : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}
  [CommRing R] [Algebra 𝔊.k R] [IsReduced R] [CommRing T] [Algebra 𝔊.k T] {w : List C.Node} {𝔖 : Setup G 𝔊 w}
open RamanujanBound

namespace Cong
variable {a : R →ₐ[𝔊.k] T} {c : ℕ} {g g' h : GL n (𝔊.L R)}

theorem euclid : Cong a c g h → Cong a c g' h → Cong a c g g' := fun ⟨A, _, p, q, e⟩ ⟨B, _, r, s, f⟩ =>
  ⟨A, B, p, r, by rw [e, f, Matrix.map_injective (𝔊.disc R).injective (q.trans s.symm)]⟩

theorem twist : Cong a c g h → Cong a c (𝔊.σ g) (𝔊.σ h) := fun ⟨A, B, p, q, e⟩ =>
  ⟨A.map Δ.σ, B.map Δ.σ, by ext i j; simpa using! congr(L.σ ($p i j)), by ext i j; simpa using! congr(L.σ ($q i j)),
    by ext i j; simpa [Δ.map_σ] using congr(Δ.σ ($e i j))⟩

theorem root (p : Cong a c g h) (l : c ≤ 𝔊.r) {k k' : GL n (𝔊.Δ R)} (e : 𝔊.incl k = 𝔊.σ g) (e' : 𝔊.incl k' = 𝔊.σ h)
    {T' : Type} [CommRing T'] [Algebra 𝔊.k T'] (b : R →ₐ[𝔊.k] T') (nil : ∀ x, a x = 0 → b x ^ 𝔊.p ^ (𝔊.F₀.f - 1) = 0) :
    k.1.map (Δ.map b) = k'.1.map (Δ.map b) := by
  obtain ⟨A, B, p, q, r⟩ := p
  obtain ⟨u, eu⟩ := (pow_dvd_pow _ l).trans 𝔊.ramified.associated.dvd
  ext i j : 1
  have : Δ.σ (algebraMap _ _ u * (A i j - B i j)) = RamanujanBound.Witt.ϖ (𝔊.ι R) • (k i j - k' i j) := (𝔊.disc R).injective (by
    have p := congr(L.σ ($p i j)); have q := congr(L.σ ($q i j))
    have e : algebraMap _ _ (k i j) = L.σ (g i j) := congr($e i j)
    have e' : algebraMap _ _ (k' i j) = L.σ (h i j) := congr($e' i j)
    simp at p q
    rw [Algebra.smul_def, RamanujanBound.Witt.ϖ, algebraMap_comm, eu]; simp [p, q, e, e']; ring)
  have zero : Δ.map a (algebraMap _ _ u * (A i j - B i j)) = 0 := by simp [show Δ.map a (A i j) = Δ.map a (B i j) from congr($r i j)]
  generalize algebraMap _ _ u * (A i j - B i j) = x at this zero
  refine sub_eq_zero.1 ((map_sub (Δ.map b) (k i j) (k' i j)).symm.trans ?_)
  generalize k i j - k' i j = y at this
  refine Δ.ext fun v => ?_
  have : y.digit v = x.digit (v.1, v.2 + 1) ^ 𝔊.p ^ (𝔊.F₀.f - 1) := sub_eq_zero.1 <| IsNilpotent.eq_zero ⟨𝔊.p ^ 1, by
    rw [← RamanujanBound.Witt.frob_apply (ι := 𝔊.ι R), map_sub, RamanujanBound.Witt.frob_apply, RamanujanBound.Witt.frob_apply, pow_one, ← pow_mul, pow_sub_one_mul 𝔊.F₀.f_pos.ne', ← 𝔊.F₀.q_eq,
      ← Δ.digit_σ, this]
    simp [Δ.digit]⟩
  rw [Δ.digit_map, Δ.digit_zero, this, map_pow]
  exact nil _ (by rw [← Δ.digit_map, zero, Δ.digit_zero])

end Cong

variable {S S' : Side G 𝔊 w} {γ γ' : G.points 𝔊.F.K} {δ : 𝔖.Γ} {g : GL n (LaurentSeries 𝔊.k)} [𝔖.Wide]

variable (S S') in
structure Overlap (g : GL n (LaurentSeries 𝔊.k)) (m s : Gal R) (a : R →ₐ[𝔊.k] T) where
  (p h : GL n R⸨X⸩)
  birkhoff : G.Birkhoff (G.last S.word (S.F.gal m)) p
  core : G.last S'.word (S'.F.gal s) ∈ G.I (loop R)
  minus : h ∈ G.NegativeUnipotentIwahori R
  lang : GeneralLinearGroup.map (Loop.map (frob 𝔊)) h * p = h
  same : ∀ j ≤ w.length, (GeneralLinearGroup.map (Loop.map (frob 𝔊)) h * S.ch m p j)⁻¹ *
    (GeneralLinearGroup.map (Loop.map (algebraMap 𝔊.k R)) g * S'.ch s 1 j) ∈ G.I (loop R)
  I : Ideal T
  nil : ∀ x ∈ I, x ^ 𝔊.p ^ (𝔊.F₀.f - 1) = 0
  one : GeneralLinearGroup.map (Loop.map ((Ideal.Quotient.mk I).comp (a : R →+* T))) h = 1

theorem loop_map_map {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (a : R →+* S) (b : S →+* T) (g : GL n R⸨X⸩) :
    GeneralLinearGroup.map (Loop.map b) (.map (Loop.map a) g) = .map (Loop.map (b.comp a)) g := rfl

def Overlap.map {R' : Type} [CommRing R'] [Algebra 𝔊.k R'] {f : R →ₐ[𝔊.k] R'} {a : R' →ₐ[𝔊.k] T} {m s} (o : Overlap S S' g m s (a.comp f)) :
    Overlap S S' g (m.map f) (s.map f) a :=
  have comm : (frob 𝔊).comp (f : R →+* R') = .comp f (frob 𝔊) := by ext; simp
  { o with
    p := .map (Loop.map f) o.p
    h := .map (Loop.map f) o.h
    birkhoff := by simpa only [map_chamber, Twist.map_gal] using o.birkhoff.map (f : R →+* R')
    core := by simpa only [map_chamber, Twist.map_gal] using! (Loop.maps (f : R →+* R')).mem_group G o.core
    minus := G.map_mem_negativeUnipotentIwahori _ o.minus
    one := by exact o.one
    lang := by simpa only [map_mul, loop_map_map, comm] using congrArg (GeneralLinearGroup.map (Loop.map (f : R →+* R'))) o.lang
    same := fun j l => by simpa [loop_map_map, comm, Side.map_rotation_chamber] using! (Loop.maps (f : R →+* R')).mem_group G (o.same j l) }

theorem Overlap.value [IsNoetherianRing T] (close : Close G 𝔊 (G.stride * w.length) (𝔊.const _ (γ.1⁻¹ * δ.1 * γ'.1)) g) {x : S.Near R} {y : S'.Near R}
    {a : R →ₐ[𝔊.k] T} (o : Overlap S S' g x.m y.m a) (J : y.J = x.J) (nil : ∀ {r}, r ∈ x.J ↔ IsNilpotent (a r)) :
    ∃ u : Fin w.length → Rˣ, ∀ e f, IsSection e f → a (f (y.family 𝔖 γ')) = a (∏ j, u j ^ e j : Rˣ) * a (f (x.family 𝔖 γ)) := by
  obtain ⟨p, h, birkhoff, core, minus, lang, same, I, root, one⟩ := o
  obtain rfl := birkhoff.unique x.birkhoff
  have short := 𝔖.short le_rfl; have := 𝔖.ramified; have len := S.lengths
  replace close : Close G 𝔊 (G.stride * w.length) (𝔊.const R (γ.1⁻¹ * δ.1 * γ'.1)) (.map (Loop.map (algebraMap 𝔊.k R)) g) :=
    Ground.map_const (Algebra.ofId 𝔊.k R) (γ.1⁻¹ * δ.1 * γ'.1) ▸ close.map _
  generalize GeneralLinearGroup.map (Loop.map (algebraMap 𝔊.k R)) g = g at close same
  have p : y.p = 1 := y.birkhoff.unique ⟨one_mem _, by simpa using core⟩
  have β : (y.lift 𝔖).β = 1 := by simpa using! (y.cong_β 𝔖 (.id _ _) (by rw [p, map_one])).map_eq
  replace same (j l) := mul_mem (p ▸ same j l) (y.bases.scaled.mem l)
  obtain ⟨H, -, near, cong⟩ := 𝔖.exists_lift ((Ideal.Quotient.mkₐ _ I).comp a) minus (by
    have l : S.front.length ≤ w.length := by omega
    have := ((close.mul (y.bases.close_chamber₂ l)).within.2.mul (within_of_mem (mul_mem x.birkhoff.plus (same _ l))).inv).mono (c' := G.stride * (10 * w.length))
      (by rw [mul_left_comm]; omega)
    simpa [S.rotated_chamber_eq_of_le_front_length le_rfl, ← len.2.1, mul_assoc, lang] using this.1) one
  have lift : Cong ((Ideal.Quotient.mkₐ _ I).comp a) _ ((𝔊.σ H)⁻¹ * H) 1 := inv_mul_cancel (𝔊.σ H) ▸ (cong_self near.σ.inv.within.1).mul (cong.euclid (by simpa using cong.twist))
  have vertex : 𝔊.map (Ideal.Quotient.mkₐ _ x.J) H = 1 := by
    obtain ⟨A, B, p, q, e⟩ := cong
    refine (Cong.map_eq ⟨A, B, p, q, Matrix.ext fun i j => Δ.ext fun v => ?_⟩).trans (map_one _)
    simpa using Ideal.Quotient.eq.2 (nil.2 ⟨_, map_sub a .. ▸ root _ (Ideal.Quotient.eq.1 (by simpa using congr(($e i j).digit v)))⟩ : (A i j).digit v - (B i j).digit v ∈ x.J)
  let l : x.Lift 𝔖 := ⟨(𝔊.σ H)⁻¹ * H, eq_inv_mul_of_mul_eq lang ▸ near.σ.inv.mul near, by simp [vertex]⟩
  obtain ⟨u, s⟩ := exists_scaled (G := G) (w := w) (a := S.ch x.m x.p 0) (m := x.bases.l) (m' := y.bases.l)
    (b := (GeneralLinearGroup.map (Loop.map (frob 𝔊)) h)⁻¹ * g * S'.ch y.m y.p 0) fun j l => by
      simpa [mul_assoc] using mul_mem (inv_mem (x.bases.scaled.mem l)) (same j l)
  have follows : (y.family 𝔖 γ').Follows γ l.β (S.ch x.m x.p) (x.bases.u * u) := by
    refine ⟨(𝔊.σ H)⁻¹ * 𝔊.const R (γ.1⁻¹ * δ.1 * γ'.1) * 𝔊.σ y.back, _, by simp [Side.Near.Bases.incl_h, Side.Near.Bases.ch, l, β, mul_assoc],
      ⟨_, δ⁻¹.2, ?_⟩, fun j le => ?_, x.bases.scaled.trans s⟩
    · exact map_eq_of_le (Ideal.Quotient.mkₐ_surjective _ x.J) (fun _ e => Ideal.Quotient.eq_zero_iff_mem.2 (J.ge (Ideal.Quotient.eq_zero_iff_mem.1 e)))
        (by simp [Side.Near.Bases.ch, vertex, mul_assoc])
    · simpa only [Side.Near.Bases.ch, mul_assoc] using! ((near.σ.inv.mul close).mul (y.bases.close_chamber₂ le)).mono (c' := G.stride * (4 * 𝔖.radius))
        (by rw [mul_left_comm]; omega)
  refine ⟨x.bases.u * u, fun e f h => ?_⟩
  rw [follows.value_eq (x.bases.follows l γ) J h, map_mul]
  refine congrArg _ (h.congr a a (IsNoetherianRing.isNilpotent_nilradical T) (Ideal.radical_isRadical _) (fun _ => nil.1) (fun _ => nil.1) ?_ (fun _ _ => rfl) rfl)
  have own := (cong_self (close_one.mono (Nat.zero_le (G.stride * 𝔖.radius)) (G := G)).within.1).mul (x.cong_β 𝔖 ((Ideal.Quotient.mkₐ _ I).comp a) (by
    have := congrArg (GeneralLinearGroup.map (Loop.map ((Ideal.Quotient.mk I).comp (a : R →+* T)))) lang
    rwa [map_mul, loop_map_map, show RingHom.comp _ (frob 𝔊) = (frob 𝔊).comp ((Ideal.Quotient.mk I).comp (a : R →+* T)) by ext; simp, ← loop_map_map, one,
      map_one, one_mul] at this))
  rw [one_mul, one_mul] at own
  exact (((cong_self (x.bases.close_chamber₂ le_rfl).inv.within.1).mul (lift.euclid own)).mul (cong_self x.close_back.within.1)).root (by omega)
    (x.bases.incl_h l γ) (x.bases.incl_h (x.lift 𝔖) γ) a fun _ e => root _ (Ideal.Quotient.eq_zero_iff_mem.1 e)

namespace Embedding.Moduli
variable {E : Embedding 𝔖} (M : E.Moduli) (t t' : M.X.G →+ ℤ) (close : Close G 𝔊 (G.stride * w.length) (𝔊.const _ (γ.1⁻¹ * δ.1 * γ'.1)) g)
include close

theorem val_overlap [Algebra.FiniteType 𝔊.k R] {m s} {a : R →ₐ[𝔊.k] T} (o : Overlap S S' g m s a) (v : S.F.cone.Near T) (v' : S'.F.cone.Near T)
    (e : v.eval = a.comp (S.coords m)) (e' : v'.eval = a.comp (S'.coords s)) :
    ∃ χ, (M.twisted S' γ' t').val v' = Variety.scale ((M.twisted S γ t).val v) χ := by
  have := v.finiteType; have := Algebra.FiniteType.isNoetherianRing 𝔊.k R; have := Algebra.FiniteType.isNoetherianRing 𝔊.k T
  have comp : (Hull.proj a).comp (Hull.of a) = a := AlgHom.ext (Hull.proj_of a)
  rw [← comp] at o
  rw [← comp, AlgHom.comp_assoc, Side.comp_coords] at e e'
  let x {S : Side G 𝔊 w} {v : S.F.cone.Near T} {m} (e : v.eval = (Hull.proj a).comp (S.coords m)) := S.nearHull a m (fun _ _ => rfl) fun f h => by
    rw [← S.comp_coords, ← e]; exact v.nilpotent.imp fun i z => z.le (Ideal.pow_mem_pow (Ideal.mem_map_of_mem _ h) i)
  obtain ⟨u, h⟩ := Overlap.value close (x := x e) (y := x e') o.map rfl Hull.mem_J
  let χ : AddChar M.X.G T := ⟨fun g => Hull.proj a (∏ j, u j ^ M.weight g j : (Hull a)ˣ), by simp, by simp [_root_.zpow_add, Finset.prod_mul_distrib]⟩
  have : M.val γ' v' = Variety.scale (M.val γ v) χ :=
    (M.thin_val γ' v').ext ((M.thin_val γ v).imp fun _ h s o => by simp [Variety.scale_apply _ _ s.mem, h s o]) (M.map_irr γ' v') fun s => by
      rw [Variety.scale_apply _ _ (M.map.map_mem s.mem), M.val_map γ (x := x e) (fun _ => Hull.mem_J.1) e, M.val_map γ' (x := x e') (fun _ => Hull.mem_J.1) e',
        h _ _ (E.isSection s), ← M.weight_deg]; rfl
  refine ⟨Side.power t' v' * χ * (Side.power t v)⁻¹, ext_forms fun s => ?_⟩
  simp [twisted, this, Variety.scale_apply _ _ s.mem, mul_assoc, ← mul_assoc (Side.power t v _), ← AddChar.map_add_eq_mul]

theorem chart_pt_eq {m s : Gal 𝔊.k} (p : G.last S.word (S.F.gal m) ∈ G.I (loop 𝔊.k)) (q : G.last S'.word (S'.F.gal s) ∈ G.I (loop 𝔊.k)) :
    (M.chart S γ t).pt (S.F.model.coords m).pt = (M.chart S' γ' t').pt (S'.F.model.coords s).pt ↔
      ∀ j ≤ w.length, (S.ch m 1 j)⁻¹ * (g * S'.ch s 1 j) ∈ G.I (loop 𝔊.k) := by
  obtain ⟨z, p⟩ : ∃ z : Path _ 𝔖, S.Lies γ m z := ⟨_, (S.point p).lies 𝔖 γ⟩
  obtain ⟨z', q⟩ : ∃ z : Path _ 𝔖, S'.Lies γ' s z := ⟨_, (S'.point q).lies 𝔖 γ'⟩
  have := 𝔖.roomy
  rw [M.chart_pt t p, M.chart_pt t' q]
  refine .trans (b := z.Moves δ⁻¹.1 z') ⟨fun e => ?_, fun h => M.pt_eq.2 ⟨_, δ⁻¹.2, h⟩⟩ (forall₂_congr fun j l => ?_)
  · obtain ⟨ε, mem, h⟩ := M.pt_eq.1 e
    have near := ((touches_pt (M := M) (by have := S.lengths; omega) p.front).within (e ▸ touches_pt (by have := S'.lengths; omega) q.front)).mul close.within.1.inv
    rw [← mul_add, M.sheet_eq (δ := ⟨ε, mem⟩) h] at near
    rwa [← eq_of_within (γ := γ) (δ := ⟨ε, mem⟩⁻¹) (δ' := δ) (N := w.length + 2 * 𝔖.small + w.length + w.length) (by omega) (by simpa [mul_assoc] using near), inv_inv]
  obtain ⟨⟨a, ca, p⟩, b, cb, q⟩ := And.intro (p.close j l) (q.close j l)
  have := (ca.inv.mul (close.mul cb)).mem_iff (by simp only [← mul_add]; exact 𝔖.lt (by omega))
  rw [← mul_mem_cancel_left p, ← mul_mem_cancel_right (inv_mem q)] at this
  simpa [mul_assoc] using this

theorem sheet_overlap {x} (p : x ∈ (M.chart S γ t).core) (q : x ∈ (M.chart S' γ' t').core) : (M.sheetAt γ x)⁻¹ * M.sheetAt γ' x = δ := by
  obtain ⟨⟨a, p⟩, b, q⟩ := And.intro (exists_touches ⟨core_subset p, subset_lowerClosure p⟩) (exists_touches ⟨core_subset q, subset_lowerClosure q⟩)
  have := 𝔖.roomy
  have near := (p.within q).mul close.within.1.inv
  rw [← mul_add] at near
  rw [p.sheetAt (by omega), q.sheetAt (by omega)]
  exact eq_of_within (γ := γ) (N := w.length + 2 * 𝔖.small + w.length + w.length) (by omega) (by simpa [mul_assoc] using near)

end Embedding.Moduli

theorem Embedding.Moduli.exists_gallery {D : List C.Node} {𝔖 : Setup G 𝔊 (D ++ D.reverse)} [𝔖.Wide] {E : Embedding 𝔖} {M : E.Moduli} {ξ} {h : G.Contracts ξ} {i t t' x}
    (p : x ∈ (M.chart (sides 𝔊 D h i) γ t).core) (q : x ∈ (M.chart (sides 𝔊 D h !i) γ' t').core) : ∃ (δ : 𝔖.Γ) (μ : _),
    (G.chain (𝔊.disc 𝔊.k) (half D i) μ (half D i).length)⁻¹ * 𝔊.const _ (γ.1⁻¹ * δ.1 * γ'.1) ∈ G.I (𝔊.disc 𝔊.k) := by
  obtain ⟨z, δ, m, p, q⟩ := exists_common p q
  suffices ∃ a μ, (𝔊.const _ γ.1)⁻¹ * a ∈ G.I (𝔊.disc 𝔊.k) ∧
      (𝔊.const _ (δ * γ'.1))⁻¹ * (a * G.chain (𝔊.disc 𝔊.k) (half D i) μ (half D i).length) ∈ G.I (𝔊.disc 𝔊.k) from
    have ⟨_, μ, p, q⟩ := this; ⟨⟨δ, m⟩, (exists_chain p (half D i) μ le_rfl).imp fun _ r => by simpa [mul_assoc] using mul_mem r (inv_mem q)⟩
  cases i
  · refine ⟨z.ch 0, z.μ, ?_, by rw [← G.chain_append_left _ _ _ D.reverse le_rfl]; rwa [z.ch_eq] at q⟩
    rw [show z.ch (sides 𝔊 D h false).front.length = _ from z.frob] at p
    simpa [Shtuka.ch, Shtuka.rel, mul_assoc] using mul_mem (σ_mem p) z.mem
  · refine ⟨z.ch D.length, fun j => z.μ (D.length + j), p, ?_⟩
    rw [z.ch_eq, G.chain_append_left _ _ _ _ le_rfl, mul_assoc (z.ch 0), half, Bool.cond_true, ← G.chain_append, ← List.length_append, ← z.ch_eq]; exact q

end ArthurParameters.Carrier
