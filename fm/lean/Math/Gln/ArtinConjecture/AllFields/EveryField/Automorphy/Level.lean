import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.LocalGroup
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.FrameChange
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TriangularFamily
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinSoluble ArtinSoluble.L Gal
open RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ} {R R' : Type} {𝒦 E E₀ : PField p} {S : D.K.Lev} {y : Arc p (2 * D.b)} {Φ : Sup₁ D}

section
variable {L B : Dom E} (i : L →ₐ[IntegerSubring₂ E] B) (hi : IsLocalHom i)
def Dom.Pt.comap (b : B.Pt) : L.Pt :=
  ⟨b.f.comp i, fun a => by simpa using b.lin a, fun _ => b.le _, fun _ h => b.lt _ fun u => h (hi.1 _ u)⟩
theorem Dom.Pt.comap_eq {b : B.Pt} {l : L.Pt} (h : ∀ a, b.f (i a) = l.f a) : b.comap i hi = l := Dom.Pt.ext (RingHom.ext h)
theorem Dom.IsMark.comap {m} (h : L.IsMark m) : B.IsMark fun b => m (b.comap i hi) :=
  ⟨fun _ => h.1 _, let ⟨k, a, e⟩ := h.2; ⟨k, i a, fun _ => e _⟩⟩

include hi in
theorem cont_map {G : Type} [TopologicalSpace G] {f : G → L} (h : IsCont L f) : IsCont B fun g => i (f g) :=
  have : IsLocalHom i.toRingHom := ⟨hi.1⟩
  h.localHom i.toRingHom

theorem TrueAt.comap [FiniteDimensional ℚ_[p] 𝒦] {C : Const p} {b : B.Pt} {w m} {ρ : 𝒦.fixingSubgroup → Mat (2 * C.b) L}
    (h : TrueAt C (b.comap i hi) w ρ m) : TrueAt C b (i w) (fun s => (ρ s).map i) fun k b => m k (b.comap i hi) := by
  obtain ⟨δ, X, pw, c, e, mk, det, per⟩ := h
  refine ⟨fun k => (i : L →* B).comp (δ k), fun s => i (X s), ⟨cont_map i hi pw.1, fun b => pw.2 (b.comap i hi)⟩,
    fun k => cont_map i hi (c k), e, fun k b => mk k (b.comap i hi), fun s => ?_, fun S _ _ _ _ f l nil k hk => ?_⟩
  · exact (i.map_det _).symm.trans (by rw [det, map_mul, map_prod]; rfl)
  · convert per S (f.comp i) (fun a => by simpa using l a) (fun a => nil (i a)) k hk using 2
    ext; simp
end

def Cmp.map (c : Cmp D.K n R) (f : R → R') : Cmp D.K n R' := fun v g => (c v g).map f

theorem DetTrivialOnTorsion.map [CommRing R] [CommRing R'] {c : Cmp D.K n R} (h : DetTrivialOnTorsion c) (f : R →+* R') : DetTrivialOnTorsion (c.map f) :=
  fun v g t => (f.map_det _).symm.trans (by rw [h v g t, map_one])

variable (S y) in
def Good (Ψ : Sup₂ D) (δ : Chars D (PadicAlgCl p)) (c : Cmp D.K (2 * D.b) (PadicAlgCl p)) : Prop :=
  DetTrivialOnTorsion c ∧ ∀ Q, Near S y Q → Q.c = c → Ψ δ Q.x Q.η

theorem Good.closed (ver : Versal S y) (cl : Closed D S E₀ Φ) (le : E₀ ≤ E) {o : ∀ v : PrimeOutsideSet D, Dec v.1.1 → Mat (2 * D.b) (PadicAlgCl p)}
    (ho : ∀ v, IsTriQ (o v)) (hE : ∀ v g i k, o v g i k ∈ E) {L : Dom E} {c : Cmp D.K (2 * D.b) L} (hc : ∀ v, IsLift (c v)) {w : L} (hw : ¬ IsUnit w)
    {m : InV D → Fin D.N → L.Pt → PadicAlgCl p} (hm : ∀ v i, L.IsMark (m v i))
    (d : L.Dense fun l => Good S y (Φ (l.f w) (m · · l)) (fun v g i => o v g i i) (c.map l.f)) (l : L.Pt) :
    Good S y (Φ (l.f w) (m · · l)) (fun v g i => o v g i i) (c.map l.f) := by
  have det : DetTrivialOnTorsion c := by
    by_contra h
    exact one_ne_zero (d 1 fun b g => (h (.of_pt hc b g.1)).elim)
  obtain ⟨B, i, P, hi, sol, ec, all, den⟩ := ver E L c hc det
  refine ⟨det.map _, fun Q nr e => ?_⟩
  obtain ⟨b, hb, rfl⟩ := all l Q nr fun _ _ => by rw [e]; rfl
  obtain rfl := b.comap_eq i hi hb
  choose o' _ ch eo using fun v => (ho v).const (hE v) B
  have eo (b : B.Pt) v g k : b.f (o' v g k k) = o v g k k := congrFun₂ (eo v b g) k k
  have := cl E le B P (i w) (fun v k b => m v k (b.comap i hi)) (fun v g k => o' v g k k) sol (fun u => hw (hi.1 _ u))
    (fun v k => (hm v k).comap i hi) ch
  simp only [Sup₂.SupportContains, eo] at this
  refine this (fun a h => den _ d a fun b ⟨nr, l, g, hb⟩ => h b ?_) b
  obtain rfl := b.comap_eq i hi hb
  exact g.2 _ nr (funext₂ fun v g => by rw [Sol.map_c, ec]; rfl)

section
variable (e : ∀ v : InV D, 𝒦.fixingSubgroup ≃ₜ* Dec v.1.1) (ρ : InV D → 𝒦.fixingSubgroup → Mat n R) (o : ∀ v : PrimeOutsideSet D, Dec v.1.1 → Mat n R)

open Classical in
def glue : Cmp D.K n R := fun v => if h : v.1.place ∈ D.V then side fun g => ρ ⟨v, h⟩ ((e ⟨v, h⟩).symm g) else o ⟨v, h⟩

theorem glue_off (v : PrimeOutsideSet D) : glue e ρ o v = o v := dif_neg v.2
theorem glue_in (v : InV D) (s) : side (glue e ρ o v) (e v s) = ρ v s := by
  rw [glue, dif_pos v.2, side_side]; exact congrArg _ ((e v).symm_apply_apply s)
theorem glue_map (f : R → R') : (glue e ρ o).map f = glue e (fun u s => (ρ u s).map f) fun v g => (o v g).map f := by
  funext v g; unfold Cmp.map glue; split_ifs
  exacts [map_side _ _ _, rfl]
theorem glue_self (c : Cmp D.K n R) : glue e (fun v s => side (c v) (e v s)) (fun v => c v) = c := by
  funext v; unfold glue; split_ifs <;> simp
variable {ρ o} in
theorem isLift_glue [CommRing R] (a : ∀ u, IsLift (ρ u)) (b : ∀ v, IsLift (o v)) (v) : IsLift (glue e ρ o v) := by
  unfold glue; split_ifs with h
  exacts [((a _).comp _).side, b ⟨v, h⟩]

theorem Good.start [FiniteDimensional ℚ_[p] 𝒦] {Y pin mem st π z} (ver : Versal S y) (cr : CritAt D S E₀ Φ (Y := Y) ⟨e, pin, mem, st, π⟩ z) (nz : Near S y z) (le : E₀ ≤ E)
    {o : ∀ v : PrimeOutsideSet D, Dec v.1.1 → Mat (2 * D.b) (PadicAlgCl p)} (ho : ∀ v, IsTriQ (o v)) (hE : ∀ v g i k, o v g i k ∈ E)
    (hz : ∀ v g i k, z.c v g i k ∈ E) {L : Dom E} {w : L} {ρ m} (fam : IsFam D.toConst w ρ m) (l₀ : L.Pt) (w0 : l₀.f w = 0)
    (e0 : ∀ (u : InV D) s, (ρ (π u) s).map l₀.f = side (z.c u) (e u s)) (tr : ∀ u, TrueAt D.toConst l₀ w (ρ u) (m u)) (l : L.Pt) :
    Good S y (Φ (l.f w) fun v i => m (π v) i l) (fun v g i => o v g i i) (glue e (fun u s => (ρ (π u) s).map l.f) o) := by
  obtain ⟨M, i, t, hi, ht, pts⟩ := exists_tri (fun v : PrimeOutsideSet D => v.1) L (Bool.rec (fun v => z.c v) o)
    (Bool.rec (fun v => cr.tri v) ho) (Bool.rec (fun v => hz v) hE)
  obtain ⟨a₀, h₀, t₀⟩ := pts false l₀
  obtain ⟨a, h₁, t₁⟩ := pts true l
  obtain rfl := a₀.comap_eq i hi h₀
  obtain rfl := a.comap_eq i hi h₁
  let c := glue e (fun u s => (ρ (π u) s).map i) t
  have hc : ∀ v, IsLift (c v) := isLift_glue e (fun u => (fam.rep (π u)).map i.toRingHom ⟨hi.1⟩) fun v => (ht v).1
  have c₀ : c.map a₀.f = z.c := (glue_map ..).trans ((congrArg₂ _ (funext₂ e0) (funext₂ t₀)).trans (glue_self e z.c))
  have c₁ : c.map a.f = glue e (fun u s => (ρ (π u) s).map (a.comap i hi).f) o := (glue_map ..).trans (congrArg₂ _ rfl (funext₂ t₁))
  have det : DetTrivialOnTorsion c := .of_pt hc a₀ (show DetTrivialOnTorsion (c.map a₀.f) from c₀ ▸ fun v g tg => by
    have T := cr.tri v
    refine .trans ?_ (Finset.prod_eq_one (s := .univ) fun k _ => T.tors g tg k)
    cases h : up v.1
    · exact Matrix.det_of_lowerTriangular _ fun i k l => T.tri g i k (by simpa [Out, h] using l)
    · exact Matrix.det_of_upperTriangular fun i k l => T.tri g i k (by simpa [Out, h] using l))
  obtain ⟨B, j, P, hj, sol, ec, all, -⟩ := ver E M c hc det
  rw [← c₁]
  refine ⟨det.map _, fun Q nr eQ => ?_⟩
  obtain ⟨b, hb, rfl⟩ := all a Q nr fun _ _ => by rw [eQ]; rfl
  obtain ⟨b₀, hb₀, ez⟩ := all a₀ z nz fun _ _ => by rw [← c₀]; rfl
  obtain rfl := b.comap_eq j hj hb
  obtain rfl := b₀.comap_eq j hj hb₀
  have ec : P.c = c.map j := funext₂ ec
  have eg := ec.trans (glue_map ..)
  have := cr.mem E le B P (j (i w)) (fun u s => ((ρ u s).map i).map j) (fun v k b => m v k ((b.comap j hj).comap i hi)) b₀ sol (ec ▸ det.map j.toRingHom)
    (fun v k => ((fam.mark v k).comap i hi).comap j hj) ez w0 (fun v => by
      rw [eg, glue_off]
      exact ⟨fun g a k h => by simp [(ht v).2.tri g a k h], fun g h k => by simp [(ht v).2.tors g h k]⟩)
    (fun v s => by rw [eg, glue_in]) (fun u => ((tr u).comap i hi).comap j hj) b
  have eo (v : PrimeOutsideSet D) g k : b.f (P.c v g k k) = o v g k k := by rw [eg, glue_off]; exact congrFun₂ (t₁ v g) k k
  simp only [Sup₂.SupportContains, eo] at this
  exact this
end

theorem Conj.symm [CommRing R] {G : Type} {x x' : G → Mat n R} (h : Conj x x') : Conj x' x := by
  obtain ⟨_, ⟨u, rfl⟩, h⟩ := h
  exact ⟨_, u⁻¹.isUnit, fun g => (SemiconjBy.units_inv_symm_left (h g).symm).symm⟩

theorem conj_side [CommRing R] {v : D.K.Prime} (e : 𝒦.fixingSubgroup ≃ₜ* Dec v) {c : Dec v → Mat n R} {V W : 𝒦.fixingSubgroup → Mat n R}
    (a : Conj (fun s => side c (e s)) V) (b : Conj W V) : Conj c (side fun g => W (e.symm g)) := by
  obtain ⟨α, ua, a⟩ := a
  obtain ⟨β, ub, b⟩ := b.symm
  have k g : side c g * (α * β) = α * β * W (e.symm g) := by simp only [mul_assoc α, ← b]; simp [← mul_assoc, ← a]
  cases h : up v
  · exact .symm ⟨_, (Matrix.isUnit_transpose _).2 (ua.mul ub), fun g => by simpa [side, h] using congrArg Matrix.transpose (k g⁻¹).symm⟩
  · exact ⟨_, ua.mul ub, fun g => by simpa [side, h] using k g⟩

theorem aut_of_near [FiniteDimensional ℚ_[p] 𝒦] {E₁ : PField p} [FiniteDimensional ℚ_[p] E₀] [FiniteDimensional ℚ_[p] E₁] {Y} {U : Pins D Y 𝒦} {w₁ V r z Ψ Aut}
    (path : Reaches D.toConst 𝒦 w₁ V) (fit : Fits D 𝒦 V r) (cV : ∀ v, Conj (fun s => side (fun g => r g.1) (U.e v s)) fun s => V s)
    (ver : Versal S y) (nz : Near S y z) (nr : Near S y (.of r))
    (cr : CritAt D S E₁ Φ U z) (cl : Closed D S E₀ Φ) (cs : Classical' D S E₀ Φ w₁ Ψ Aut) : Aut fun g => r g := by
  obtain ⟨e, pin, _, _, π⟩ := U
  obtain ⟨V₀, ord, eV⟩ := cr.ord
  choose o ho co wt using fit.ord
  obtain ⟨E₂, fd, l₀, l₁, hE, hz⟩ : ∃ E : PField p, FiniteDimensional ℚ_[p] E ∧ E₀ ≤ E ∧ E₁ ≤ E ∧ (∀ v g i k, o v g i k ∈ E) ∧ ∀ v g i k, z.c v g i k ∈ E := by
    choose A _ hA using fun v => (ho v).finite
    choose B _ hB using fun v => (cr.tri v).finite
    exact ⟨E₀ ⊔ E₁ ⊔ ((⨆ v, A v) ⊔ ⨆ v, B v), inferInstance, le_sup_left.trans le_sup_left, le_sup_right.trans le_sup_left,
      fun v g i k => SetLike.le_def.1 ((le_iSup A v).trans (le_sup_left.trans le_sup_right)) (hA v g i k),
      fun v g i k => SetLike.le_def.1 ((le_iSup B v).trans (le_sup_right.trans le_sup_right)) (hB v g i k)⟩
  let δ : Chars D _ := fun v g i => o v g i i
  have fam {E} (le : E₂ ≤ E) {L : Dom E} {ρ : InV D → _ → Mat (2 * D.b) L} (h : ∀ u, IsLift (ρ u)) :
      ∃ c : Cmp D.K (2 * D.b) L, (∀ v, IsLift (c v)) ∧ ∀ l : L.Pt, glue e (fun u s => (ρ u s).map l.f) o = c.map l.f := by
    choose o' lo _ eo using fun v => (ho v).const (fun g i k => le (hE v g i k)) L
    exact ⟨glue e ρ o', isLift_glue e h lo, fun l => by simp only [glue_map, eo]⟩
  have cl₂ E (le : E₂ ≤ E) (L : Dom E) (c : Cmp D.K (2 * D.b) L) (hc : ∀ v, IsLift (c v)) :
      L.Dense (fun l => Good S y Ψ δ (c.map l.f)) → ∀ l : L.Pt, Good S y Ψ δ (c.map l.f) :=
    Good.closed ver cs.closed (l₀.trans le) ho (fun v g i k => le (hE v g i k)) hc not_isUnit_zero (m := fun _ _ _ => 1)
      fun _ _ => ⟨fun _ => one_ne_zero, 0, 1, by simp⟩
  let c : Cmp D.K (2 * D.b) (PadicAlgCl p) := fun _ g => r g.1
  have lc v : IsLiftQ (c v) := fit.rep.comp (Dec v.1).subtype continuous_subtype_val
  have G : Good S y Ψ δ (glue e (fun v s => side (c (π v)) (e (π v) s)) o) := by
    refine path (InV D) E₂ V₀ (fun w W m => Good S y (Φ w fun v => m (π v)) δ (glue e (fun v => W (π v)) o)) (fun W => Good S y Ψ δ (glue e (fun v => W (π v)) o))
      ⟨fd, ord, fun E le L w ρ m F => ?_, fun E le L w ρ m F => ?_, ?_, fun E le L ρ F => ?_⟩ (fun v s => side (c v) (e v s))
      fun v => ⟨(lc v).side.comp (e v).toMonoidHom (e v).continuous, cV v⟩
    · exact fun l w0 e0 => Good.start e ver cr nz (l₁.trans le) ho (fun v g i k => le (hE v g i k)) (fun v g i k => le (hz v g i k)) F l w0
        fun v s => (e0 _ s).trans (eV v s).symm
    · obtain ⟨c, hc, ec⟩ := fam le fun v => F.rep (π v)
      simp only [ec]
      exact Good.closed ver cl (l₀.trans le) ho (fun v g i k => le (hE v g i k)) hc F.w fun v => F.mark (π v)
    · obtain ⟨t, lt, H⟩ := cs.control
      exact ⟨t, lt, fun W m g ne sm => ⟨g.1, fun Q a b => H _ (fun v => ne (π v)) (fun v => (pin v).resDeg ▸ sm (π v)) _ _ _ (g.2 Q a b)⟩⟩
    · obtain ⟨c, hc, ec⟩ := fam le fun v => F (π v)
      simp only [ec]
      exact cl₂ E le L c hc
  have : Good S y Ψ δ c := by
    refine conj_closed (G := fun v : WildPrime D.K => Dec v.1) E₂ (Φ := Good S y Ψ δ) cl₂ (fun a a' γ hγ eq g => ⟨fun v s t => ?_, fun Q n h => ?_⟩) (fun v => ?_) G
    · have := congrArg Matrix.det (eq v s)
      rw [Matrix.det_mul, Matrix.det_mul, g.1 v s t, mul_comm] at this
      refine mul_left_cancel₀ (fun h => ?_) this
      obtain ⟨x, ne, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
      have pos := norm_pos_iff.2 ne
      refine lt_irrefl ‖x‖ ((pi_norm_lt_iff pos).2 fun i => ?_)
      obtain ⟨k, -, hk⟩ := IsUltrametricDist.exists_norm_finset_sum_le_of_nonempty Finset.univ_nonempty fun k => (γ v - 1) i k * x k
      have : ∑ k, (γ v - 1) i k * x k = -x i := show (γ v - 1).mulVec x i = _ by simp [Matrix.sub_mulVec, hx]
      rw [this, norm_neg, norm_mul] at hk
      exact hk.trans_lt ((mul_le_mul_of_nonneg_left (norm_le_pi_norm x k) (norm_nonneg _)).trans_lt (mul_lt_of_lt_one_left pos (hγ v i k)))
    · exact (g.2 _ (n.conj (c := a) hγ (h ▸ eq)) rfl :)
    · by_cases h : v.1.place ∈ D.V
      · rw [glue, dif_pos h]
        exact ⟨(((lc _).side.comp (e (π ⟨v, h⟩)).toMonoidHom (e _).continuous).comp (e ⟨v, h⟩).symm.toMonoidHom (e _).symm.continuous).side,
          lc v, conj_side (e ⟨v, h⟩) (cV ⟨v, h⟩) (cV (π ⟨v, h⟩))⟩
      · rw [glue_off e _ o ⟨v, h⟩]
        exact ⟨(ho ⟨v, h⟩).toIsLiftQ, lc v, co ⟨v, h⟩⟩
  exact cs.auto δ _ fit.rep (fun g ⟨w, a, b⟩ => fit.unr w a g ⟨b, g.2⟩) wt (this.2 _ nr rfl)

end ArtinAllFields.EF.EveryFieldAutomorphy
