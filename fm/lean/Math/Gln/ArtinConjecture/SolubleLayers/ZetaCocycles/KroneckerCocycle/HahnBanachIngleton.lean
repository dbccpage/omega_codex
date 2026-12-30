import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ComplexMultiplication
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Witt
open Filter Topology
namespace ArtinSoluble.Z.K.Witt
variable {p : ℕ} [Fact p.Prime]

instance : IsDiscreteValuationRing (Witt p) := inferInstanceAs (IsDiscreteValuationRing (WittSubring p))
instance : CompleteSpace (Witt p) := inferInstanceAs (CompleteSpace (WittSubring p))

theorem irreducible : Irreducible (p : Witt p) := WittSubring.irreducible

theorem p_mul_dvd {a b : Witt p} (h : ¬ a ∣ b) : b * p ∣ a := by
  obtain ⟨c, rfl⟩ := (ValuationRing.dvd_total a b).resolve_left h
  exact mul_dvd_mul_left _ (not_not.1 fun e => h ((show IsUnit c from WittSubring.isUnit e).mul_right_dvd.2 dvd_rfl))

theorem dvd_iff {a b : Witt p} : a ∣ b ↔ ‖b.1‖ ≤ ‖a.1‖ := by
  refine ⟨WittSubring.norm_le_of_dvd, fun h => not_not.1 fun e => ?_⟩
  have : ‖a.1‖ ≤ ‖b.1 * p‖ := WittSubring.norm_le_of_dvd (p_mul_dvd e)
  have hb : b ≠ 0 := by rintro rfl; simp at e
  rw [norm_mul] at this
  exact (h.trans this).not_gt (mul_lt_of_lt_one_right (by simpa using hb) WittSubring.norm_p)

theorem norm_le (a : Witt p) : ‖a.1‖ ≤ 1 := by simpa using dvd_iff.1 (one_dvd a)

theorem spherical (S : Set (Witt p × Witt p)) (h : ∀ i ∈ S, ∀ j ∈ S, i.1 ∣ j.1 → i.1 ∣ i.2 - j.2) :
    ∃ w, ∀ i ∈ S, i.1 ∣ i.2 - w := by
  obtain rfl | ⟨i₀, h₀⟩ := S.eq_empty_or_nonempty
  · exact ⟨0, fun _ => False.elim⟩
  by_cases! e : ∃ j ∈ S, ∀ i ∈ S, i.1 ∣ j.1
  · obtain ⟨j, hj, e⟩ := e; exact ⟨j.2, fun i hi => h i hi j hj (e i hi)⟩
  have (r : ℕ) : ∃ j ∈ S, (p : Witt p) ^ r ∣ j.1 := by
    induction r with
    | zero => exact ⟨i₀, h₀, by simp⟩
    | succ r ih =>
      obtain ⟨j, hj, d⟩ := ih; obtain ⟨i, hi, e⟩ := e j hj
      exact ⟨i, hi, pow_succ (p : Witt p) r ▸ (mul_dvd_mul_right d _).trans (p_mul_dvd e)⟩
  choose j j1 j2 using this
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete (u := fun r => (j r).2) <|
    cauchySeq_of_le_geometric ‖(p : ℂ_[p])‖ 1 WittSubring.norm_p fun r => by
      have : (p : Witt p) ^ r ∣ (j r).2 - (j (r + 1)).2 := (ValuationRing.dvd_total (j r).1 (j (r + 1)).1).elim
        (fun d => (j2 r).trans (h _ (j1 _) _ (j1 _) d))
        fun d => dvd_sub_comm.1 (((pow_dvd_pow _ r.le_succ).trans (j2 _)).trans (h _ (j1 _) _ (j1 _) d))
      rw [Subtype.dist_eq, dist_eq_norm]; simpa using dvd_iff.1 this
  refine ⟨w, fun i hi => dvd_iff.2 (le_of_tendsto (hw.const_sub i.2).norm ?_)⟩
  obtain ⟨r, hr⟩ := IsDiscreteValuationRing.associated_pow_irreducible (x := i.1)
    (fun z => by obtain ⟨_, _, e⟩ := e i hi; simp [z] at e) irreducible
  filter_upwards [eventually_ge_atTop r] with s hs
  exact dvd_iff.1 (h _ hi _ (j1 s) ((hr.dvd.trans (pow_dvd_pow _ hs)).trans (j2 s)))

theorem ingleton {M : Type*} [AddCommGroup M] [Module (Witt p) M] (G : Submodule (Witt p) (M × Witt p))
    (h : ∀ (b : Witt p) x w, (b • x, w) ∈ G → b ∣ w) : ∃ f : M →ₗ[Witt p] Witt p, ∀ g ∈ G, f g.1 = g.2 := by
  obtain ⟨R, le, hR, max⟩ := zorn_le_nonempty₀ {R : Submodule (Witt p) (M × Witt p) | ∀ (b : Witt p) x w, (b • x, w) ∈ R → b ∣ w}
    (fun c hc ch y hy => ⟨sSup c, fun b x w m =>
      let ⟨_, h, m⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ ch.directedOn).1 m; hc h b x w m, fun _ => le_sSup⟩) G h
  have sat (a : Witt p) (ha : a ≠ 0) (g) (hg : a • g ∈ R) : g ∈ R := by
    have mem (g) : g ∈ (Submodule.torsion (Witt p) _).comap R.mkQ ↔ ∃ a : nonZeroDivisors (Witt p), a.1 • g ∈ R :=
      exists_congr fun a => Submodule.Quotient.mk_eq_zero R (x := a.1 • g)
    refine max (fun b x w m => ?_) (fun g m => (mem g).2 ⟨1, R.smul_mem _ m⟩) ((mem g).2 ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩, hg⟩)
    obtain ⟨a, m⟩ := (mem _).1 m
    rw [Prod.smul_mk, smul_smul] at m
    exact (mul_dvd_mul_iff_left (nonZeroDivisors.coe_ne_zero a)).1 (hR _ _ _ m)
  have tot (x : M) : ∃ w, (x, w) ∈ R := by
    obtain ⟨w, hw⟩ := spherical {i | ∃ y : M, (x + i.1 • y, i.2) ∈ R} fun i ⟨y, hy⟩ j ⟨z, hz⟩ ⟨c, e⟩ =>
      hR _ (y - c • z) _ (by simpa [e, smul_sub, mul_smul] using sub_mem hy hz)
    refine ⟨w, max (y := R ⊔ .span _ {(x, w)}) (fun b y u m => ?_) le_sup_left
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))⟩
    obtain ⟨a, m⟩ : ∃ a : Witt p, (b • y + a • x, u + a * w) ∈ R := by
      obtain ⟨g, hg, z, hz, e⟩ := Submodule.mem_sup.1 m
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
      exact ⟨-a, by simpa [eq_sub_of_add_eq e, sub_eq_add_neg] using hg⟩
    by_cases d : b ∣ a
    · obtain ⟨c, rfl⟩ := d
      exact (dvd_add_left ((dvd_mul_right b c).mul_right w)).1 (hR b (y + c • x) _ (by simpa [mul_smul] using m))
    obtain ⟨c, rfl⟩ := (ValuationRing.dvd_total b a).resolve_left d
    rw [mul_smul, ← smul_add, add_comm (c • y)] at m
    obtain ⟨v, e⟩ := hR _ _ _ m
    rw [e] at m
    rw [eq_sub_of_add_eq e, ← mul_sub]
    exact mul_dvd_mul_left _ (hw (c, v) ⟨y, sat a (by rintro rfl; simp at d) _ m⟩)
  choose f hf using tot
  have uniq (g) (hg : g ∈ R) : f g.1 = g.2 :=
    sub_eq_zero.1 (zero_dvd_iff.1 (hR 0 0 _ (by simpa [Prod.sub_def] using sub_mem (hf g.1) hg)))
  exact ⟨⟨⟨f, fun x y => uniq _ (add_mem (hf x) (hf y))⟩, fun a x => uniq _ (R.smul_mem a (hf x))⟩, fun g h => uniq g (le h)⟩

theorem exists_lim {I : Type*} (l : Filter I) [l.NeBot] :
    ∃ L : (I → Witt p) →ₗ[Witt p] Witt p, ∀ a w, (∀ᶠ i in l, a i = w) → L a = w := by
  obtain ⟨L, hL⟩ := ingleton (p := p) (M := I → Witt p)
    ⟨⟨⟨{g | ∀ᶠ i in l, g.1 i = g.2}, fun h h' => (h.and h').mono fun i e => congrArg₂ (· + ·) e.1 e.2⟩, .of_forall fun _ => rfl⟩,
      fun c _ h => Eventually.mono h fun i e => congrArg (c * ·) e⟩
    fun b x w h => let ⟨i, e⟩ := Eventually.exists (f := l) h; ⟨x i, e.symm⟩
  exact ⟨L, fun a w h => hL (a, w) h⟩

end ArtinSoluble.Z.K.Witt
