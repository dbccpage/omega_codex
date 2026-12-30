import Gln.Functoriality.SmallRank.EtaleCohomology.AffineLine.ShriekFunctoriality
import Gln.Functoriality.SmallRank.EtaleCohomology.AffineLine.Sections
import Gln.Functoriality.SmallRank.EtaleCohomology.AffineLine.ProjectiveLine
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {S S' : SmallScheme₂} {l k : ℕ}
variable [hΛ : Coef Λ l k]

structure sectionGysinData (Q : P1 S) {ζ : Γ(S, ⊤)} (hζ : Prim (l ^ k) ζ) (s : Γ(S, ⊤)) {M : D Λ S} {K : D Λ Q.A}
    (χ : DerivedArrowOver (Q.j ≫ Q.p) 0 K M) (x : ShriekPushforward Q K) where
  γ : DerivedArrowOver (𝟙 S) 2 x.L M
  cart : γ.IsCartesianOfDegree
  σ : S ⟶ Q.A
  hσ : σ ≫ Q.j ≫ Q.p = 𝟙 S
  hs : fn σ Q.t = s
  P : D Λ Q.A
  ρ : DerivedArrowOver (𝟙 Q.A) 0 P K
  hρ : IsRes (SectionZeroSet (Q.t - fn (Q.j ≫ Q.p) s)) ρ
  ψ : DerivedArrowOver σ 0 M P
  hψ : ψ.IsPush
  hχ : (ψ.comp ρ σ 0).comp χ (𝟙 S) 0 hσ = DerivedArrowOver.id M
  y : ShriekPushforward Q P
  b : DerivedArrowOver (𝟙 S) 2 x.L y.L
  hb : x.Map y (kummerGysinArrow (l ^ k) (hζ.fn (Q.j ≫ Q.p)) _ hρ) b
  hγ : γ.comp ((ψ.comp y.e (σ ≫ Q.j) 0).comp y.φ (𝟙 S) 0 (by rw [Category.assoc]; exact hσ)) (𝟙 S) 2 = b

omit [CommRing Λ] hΛ in
theorem isClosedImmersion_affineLine_section (Q : P1 S) {σ : S ⟶ Q.A} (hσ : σ ≫ Q.j ≫ Q.p = 𝟙 S) : IsClosedImmersion σ := by
  have : IsClosedImmersion ((σ ≫ Q.j) ≫ Q.p) := by rw [Category.assoc, hσ]; infer_instance
  have h1 : IsClosedImmersion (σ ≫ Q.j) := IsClosedImmersion.of_comp (σ ≫ Q.j) Q.p
  exact IsClosedImmersion.of_comp σ Q.j

omit [CommRing Λ] hΛ in
theorem projLineCartesianSquare_comm {Q' : P1 S'} {Q : P1 S} {g : S' ⟶ S} (d : ProjLineCartesianSquare Q' Q g) :
    d.a ≫ Q.j ≫ Q.p = (Q'.j ≫ Q'.p) ≫ g := by
  rw [← Category.assoc, d.h₂, ← d.h₁, Category.assoc, d.h₃, ← d.h₄, Category.assoc]

omit hΛ in
theorem projLineCartesianSquare_map_comp {S'' : SmallScheme₂} {Q'' : P1 S''} {Q' : P1 S'} {Q : P1 S} {g₁ : S'' ⟶ S'} {g₂ : S' ⟶ S} {g₃ : S'' ⟶ S}
    (d₁ : ProjLineCartesianSquare Q'' Q' g₁) (d₂ : ProjLineCartesianSquare Q' Q g₂)
    (d : ProjLineCartesianSquare Q'' Q g₃) (hG : d₁.G ≫ d₂.G = d.G) (ha : d₁.a ≫ d₂.a = d.a) (hg : g₁ ≫ g₂ = g₃) {C₁ : D Λ Q''.A}
    {C₂ : D Λ Q'.A} {C₃ : D Λ Q.A} {x : ShriekPushforward Q'' C₁} {y : ShriekPushforward Q' C₂} {z : ShriekPushforward Q C₃} {m₁ m₂ : ℤ}
    {v₁ : DerivedArrowOver d₁.a m₁ C₁ C₂} {v₂ : DerivedArrowOver d₂.a m₂ C₂ C₃} {w₁ : DerivedArrowOver g₁ m₁ x.L y.L} {w₂ : DerivedArrowOver g₂ m₂ y.L z.L}
    (h₁ : d₁.Map x y v₁ w₁) (h₂ : d₂.Map y z v₂ w₂) (c : ℤ) (hc : m₁ + m₂ = c) :
    d.Map x z (v₁.comp v₂ d.a c ha hc) (w₁.comp w₂ g₃ c hg hc) := by
  subst hc; exact ProjLineCartesianSquare.map_comp d₁ d₂ d hG ha hg h₁ h₂

include hΛ

theorem gam_exists [IsQuasiCompactSeparated S] (Q : P1 S) {ζ : Γ(S, ⊤)} (hζ : Prim (l ^ k) ζ) (s : Γ(S, ⊤)) {M : D Λ S}
    (hM : Bdd M) {K : D Λ Q.A} {χ : DerivedArrowOver (Q.j ≫ Q.p) 0 K M} (hχ : χ.IsCartesianOfDegree) (x : ShriekPushforward Q K) :
    Nonempty (sectionGysinData Q hζ s χ x) := by
  obtain ⟨σ, h1, h2, h3⟩ := exists_section_sectionZeroSet_eq_range₂ Q.a1 s
  have := isClosedImmersion_affineLine_section Q h1
  obtain ⟨α, hα⟩ := (hχ.bij σ (𝟙 S) h1 0 0 (add_zero 0) M).2 (DerivedArrowOver.id M)
  simp only at hα
  have hαc : α.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hα ▸ DerivedArrowOver.id_isCartesianOfDegree M) hχ
  obtain ⟨a, ha⟩ := hχ.bdd hM
  obtain ⟨J, P, R, -, hr, hge, -⟩ := exists_res_tri (isClosed_sectionZeroSet (Q.t - fn (Q.j ≫ Q.p) s)) K
  have hr' : IsRes (Set.range σ) R.b := h3 ▸ hr
  obtain ⟨ψ, hψ, -, hw⟩ := hr'.exists_push σ hαc
  obtain ⟨y⟩ := nonempty_shriekPushforward_of_bdd Q ⟨a, (hge a ha).2⟩
  obtain ⟨b, hb, -⟩ := (ProjLineCartesianSquare.id Q).exists_map x y (kummerGysinArrow (l ^ k) (hζ.fn (Q.j ≫ Q.p)) _ hr)
  have hbc : b.IsCartesianOfDegree := gamma_isCartesianOfDegree Q hζ s hM hχ hr x y b hb
  have hc : ((ψ.comp y.e (σ ≫ Q.j) 0).comp y.φ (𝟙 S) 0 (by rw [Category.assoc]; exact h1)).IsCartesianOfDegree :=
    isCartesianOfDegree_shriek_of_section Q h1 hψ y
  obtain ⟨γ, hγ⟩ := (hc.bij (𝟙 S) (𝟙 S) (Category.id_comp _) 2 2 (add_zero 2) x.L).2 b
  simp only at hγ
  exact ⟨⟨γ, DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (hγ ▸ hbc) hc, σ, h1, h2, P, R.b, hr, ψ, hψ, by rw [hw]; exact hα, y, b, hb, hγ⟩⟩

section nat
variable {Q' : P1 S'} {Q : P1 S} {g : S' ⟶ S} (d : ProjLineCartesianSquare Q' Q g) (ht : fn d.a Q.t = Q'.t)
  {ζ : Γ(S, ⊤)} {ζ' : Γ(S', ⊤)} {hζ : Prim (l ^ k) ζ} {hζ' : Prim (l ^ k) ζ'}
  {s : Γ(S, ⊤)} {s' : Γ(S', ⊤)} (e₂ : s' = fn g s) {M : D Λ S} {K : D Λ Q.A} {M' : D Λ S'} {K' : D Λ Q'.A}
  {χ : DerivedArrowOver (Q.j ≫ Q.p) 0 K M} {χ' : DerivedArrowOver (Q'.j ≫ Q'.p) 0 K' M'} {x : ShriekPushforward Q K} {x' : ShriekPushforward Q' K'}
  (G : sectionGysinData Q hζ s χ x) (G' : sectionGysinData Q' hζ' s' χ' x')

include ht e₂ in
theorem section_comp_comm : G'.σ ≫ d.a = g ≫ G.σ := by
  have hf := projLineCartesianSquare_comm d
  refine (Q.a1 S' g fun _ => s').unique ⟨?_, fun _ => ?_⟩ ⟨?_, fun _ => ?_⟩
  · rw [Category.assoc, hf, ← Category.assoc, G'.hσ, Category.id_comp]
  · rw [fn_comp_eq_fn_fn₂, ht, G'.hs]
  · rw [Category.assoc, G.hσ, Category.comp_id]
  · rw [fn_comp_eq_fn_fn₂, G.hs, e₂]

include ht e₂ in
theorem gysin_source_naturality {m : ℤ} (u : DerivedArrowOver g m M' M) (v : DerivedArrowOver d.a m K' K)
    (hv : χ'.comp u ((Q'.j ≫ Q'.p) ≫ g) m rfl (zero_add m) = v.comp χ ((Q'.j ≫ Q'.p) ≫ g) m (projLineCartesianSquare_comm d) (add_zero m))
    (ξ : DerivedArrowOver d.a m G'.P G.P) (hξ : ξ.comp G.ρ d.a m = G'.ρ.comp v d.a m) :
    G'.ψ.comp ξ (g ≫ G.σ) m (section_comp_comm d ht e₂ G G') = u.comp G.ψ (g ≫ G.σ) m := by
  have hs := section_comp_comm d ht e₂ G G'
  have := isClosedImmersion_affineLine_section Q G.hσ
  have hf := projLineCartesianSquare_comm d
  have hc : G.ψ.IsCartesianOfDegree := G.hψ.isCartesianOfDegree_closed
  obtain ⟨α, hα⟩ := (hc.bij g (g ≫ G.σ) rfl m m (add_zero m) M').2 (G'.ψ.comp ξ (g ≫ G.σ) m hs)
  simp only at hα
  suffices α = u by rw [← hα, this]
  have q1 : (g ≫ G.σ) ≫ Q.j ≫ Q.p = g := by rw [Category.assoc, G.hσ, Category.comp_id]
  have q2 : G.σ ≫ 𝟙 _ = G.σ := Category.comp_id _
  have q3 : G'.σ ≫ 𝟙 _ = G'.σ := Category.comp_id _
  have q4 : G'.σ ≫ (Q'.j ≫ Q'.p) ≫ g = g := by rw [← Category.assoc, G'.hσ, Category.id_comp]
  have q5 : 𝟙 S' ≫ g = g := Category.id_comp _
  have q6 : (g ≫ G.σ) ≫ 𝟙 _ = g ≫ G.σ := Category.comp_id _
  have q7 : 𝟙 Q'.A ≫ d.a = d.a := Category.id_comp _
  have q8 : d.a ≫ 𝟙 _ = d.a := Category.comp_id _
  have hχ := G.hχ
  have hχ' := G'.hχ
  calc α = α.comp ((G.ψ.comp G.ρ G.σ 0).comp χ (𝟙 S) 0 G.hσ) g m := by rw [hχ, DerivedArrowOver.comp_id]
    _ = (α.comp (G.ψ.comp G.ρ G.σ 0) (g ≫ G.σ) m).comp χ g m := (DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _).symm
    _ = ((α.comp G.ψ (g ≫ G.σ) m).comp G.ρ (g ≫ G.σ) m).comp χ g m := by
        rw [DerivedArrowOver.comp_assoc α G.ψ G.ρ rfl q2 q6 (add_zero m) (add_zero 0) (add_zero m)]
    _ = ((G'.ψ.comp ξ (g ≫ G.σ) m hs).comp G.ρ (g ≫ G.σ) m).comp χ g m := by rw [hα]
    _ = (G'.ψ.comp (ξ.comp G.ρ d.a m) (g ≫ G.σ) m hs).comp χ g m := by
        rw [DerivedArrowOver.comp_assoc G'.ψ ξ G.ρ hs q8 q6 (zero_add m) (add_zero m) (add_zero m)]
    _ = (G'.ψ.comp (G'.ρ.comp v d.a m) (g ≫ G.σ) m hs).comp χ g m := by rw [hξ]
    _ = ((G'.ψ.comp G'.ρ G'.σ 0).comp v (g ≫ G.σ) m hs).comp χ g m := by
        rw [DerivedArrowOver.comp_assoc G'.ψ G'.ρ v q3 q7 hs (add_zero 0) (zero_add m) (zero_add m)]
    _ = (G'.ψ.comp G'.ρ G'.σ 0).comp (v.comp χ ((Q'.j ≫ Q'.p) ≫ g) m hf) g m :=
        DerivedArrowOver.comp_assoc _ _ _ hs hf q1 (zero_add m) (add_zero m) (add_zero m)
    _ = (G'.ψ.comp G'.ρ G'.σ 0).comp (χ'.comp u ((Q'.j ≫ Q'.p) ≫ g) m) g m := by rw [hv]
    _ = ((G'.ψ.comp G'.ρ G'.σ 0).comp χ' (𝟙 S') 0 G'.hσ).comp u g m :=
        (DerivedArrowOver.comp_assoc _ _ _ G'.hσ rfl q5 (add_zero 0) (zero_add m) (zero_add m)).symm
    _ = u := by rw [hχ', DerivedArrowOver.id_comp]

include ht e₂ in
theorem shriek_section_iso_naturality {m : ℤ} (u : DerivedArrowOver g m M' M) (ξ : DerivedArrowOver d.a m G'.P G.P)
    (hk : G'.ψ.comp ξ (g ≫ G.σ) m (section_comp_comm d ht e₂ G G') = u.comp G.ψ (g ≫ G.σ) m)
    (W : DerivedArrowOver g m G'.y.L G.y.L) (hW : d.Map G'.y G.y ξ W) :
    ((G'.ψ.comp G'.y.e (G'.σ ≫ Q'.j) 0).comp G'.y.φ (𝟙 S') 0
        (by rw [Category.assoc]; exact G'.hσ)).comp W g m =
      u.comp ((G.ψ.comp G.y.e (G.σ ≫ Q.j) 0).comp G.y.φ (𝟙 S) 0 (by rw [Category.assoc]; exact G.hσ)) g m := by
  obtain ⟨ξ', b1, b2⟩ := hW
  have hs := section_comp_comm d ht e₂ G G'
  have q1 : (G'.σ ≫ Q'.j) ≫ Q'.p = 𝟙 S' := by rw [Category.assoc]; exact G'.hσ
  have q2 : (G.σ ≫ Q.j) ≫ Q.p = 𝟙 S := by rw [Category.assoc]; exact G.hσ
  have q3 : (G'.σ ≫ Q'.j) ≫ d.G = g ≫ G.σ ≫ Q.j := by
    rw [Category.assoc, d.h₁, ← d.h₂, ← Category.assoc, hs, Category.assoc]
  have q4 : G'.σ ≫ d.ja = g ≫ G.σ ≫ Q.j := by rw [← d.h₁, ← Category.assoc]; exact q3
  have q5 : (g ≫ G.σ) ≫ Q.j = g ≫ G.σ ≫ Q.j := Category.assoc _ _ _
  have q6 : (g ≫ G.σ ≫ Q.j) ≫ Q.p = g := by rw [Category.assoc, q2, Category.comp_id]
  have q7 : 𝟙 S' ≫ g = g := Category.id_comp _
  have key : (G'.ψ.comp G'.y.e (G'.σ ≫ Q'.j) 0).comp ξ' (g ≫ G.σ ≫ Q.j) m q3 =
      u.comp (G.ψ.comp G.y.e (G.σ ≫ Q.j) 0) (g ≫ G.σ ≫ Q.j) m := by
    calc _ = G'.ψ.comp (G'.y.e.comp ξ' d.ja m d.h₁) (g ≫ G.σ ≫ Q.j) m q4 := DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _
      _ = G'.ψ.comp (ξ.comp G.y.e d.ja m d.h₂) (g ≫ G.σ ≫ Q.j) m q4 := by rw [b1]
      _ = (G'.ψ.comp ξ (g ≫ G.σ) m hs).comp G.y.e (g ≫ G.σ ≫ Q.j) m q5 :=
          (DerivedArrowOver.comp_assoc _ _ _ hs d.h₂ q5 _ _ _).symm
      _ = (u.comp G.ψ (g ≫ G.σ) m).comp G.y.e (g ≫ G.σ ≫ Q.j) m q5 := by rw [hk]
      _ = _ := DerivedArrowOver.comp_assoc _ _ _ rfl rfl q5 _ _ _
  calc _ = (G'.ψ.comp G'.y.e (G'.σ ≫ Q'.j) 0).comp (G'.y.φ.comp W d.pg m d.h₄) g m
        (by rw [← d.h₄, ← Category.assoc, q1, Category.id_comp]) := DerivedArrowOver.comp_assoc _ _ _ _ _ _ _ _ _
    _ = (G'.ψ.comp G'.y.e (G'.σ ≫ Q'.j) 0).comp (ξ'.comp G.y.φ d.pg m d.h₃) g m
        (by rw [← d.h₄, ← Category.assoc, q1, Category.id_comp]) := by rw [b2]
    _ = ((G'.ψ.comp G'.y.e (G'.σ ≫ Q'.j) 0).comp ξ' (g ≫ G.σ ≫ Q.j) m q3).comp G.y.φ g m q6 :=
        (DerivedArrowOver.comp_assoc _ _ _ q3 d.h₃ q6 _ _ _).symm
    _ = (u.comp (G.ψ.comp G.y.e (G.σ ≫ Q.j) 0) (g ≫ G.σ ≫ Q.j) m).comp G.y.φ g m q6 := by rw [key]
    _ = _ := DerivedArrowOver.comp_assoc _ _ _ rfl q2 q6 _ _ _

include ht e₂ in
theorem gysin_naturality (e₁ : ζ' = fn g ζ) {m : ℤ} (u : DerivedArrowOver g m M' M) (v : DerivedArrowOver d.a m K' K)
    (hv : χ'.comp u ((Q'.j ≫ Q'.p) ≫ g) m rfl (zero_add m) = v.comp χ ((Q'.j ≫ Q'.p) ≫ g) m (projLineCartesianSquare_comm d) (add_zero m))
    (w : DerivedArrowOver g m x'.L x.L) (hw : d.Map x' x v w) : G'.γ.comp u g (m + 2) = w.comp G.γ g (m + 2) := by
  have hf := projLineCartesianSquare_comm d
  have e₁' : fn (Q'.j ≫ Q'.p) ζ' = fn d.a (fn (Q.j ≫ Q.p) ζ) := by rw [e₁, ← fn_comp_eq_fn_fn₂, ← fn_comp_eq_fn_fn₂, hf]
  have e₂' : Q'.t - fn (Q'.j ≫ Q'.p) s' = fn d.a (Q.t - fn (Q.j ≫ Q.p) s) := by
    rw [fn_sub₂, ht, e₂, ← fn_comp_eq_fn_fn₂, ← fn_comp_eq_fn_fn₂, hf]
  obtain ⟨ξ, hξ, -⟩ := IsRes.lift v G'.hρ G.hρ (isClosed_sectionZeroSet _) (sectionZeroSet_subset_preimage e₂')
  have wb := bet_naturality (hζ.fn (Q.j ≫ Q.p)) v ξ hξ (hζ'.fn (Q'.j ≫ Q'.p)) e₁' e₂' G'.hρ G.hρ
  obtain ⟨W, hW, -⟩ := d.exists_map G'.y G.y ξ
  have st : G'.b.comp W g (m + 2) = w.comp G.b g (m + 2) := by
    have a1 : d.Map x' G.y ((kummerGysinArrow (l ^ k) (hζ'.fn (Q'.j ≫ Q'.p)) _ G'.hρ).comp ξ d.a (m + 2))
        (G'.b.comp W g (m + 2)) :=
      projLineCartesianSquare_map_comp (ProjLineCartesianSquare.id Q') d d (Category.id_comp _) (Category.id_comp _) (Category.id_comp _) G'.hb hW (m + 2)
        (by omega)
    have a2 : d.Map x' G.y (v.comp (kummerGysinArrow (l ^ k) (hζ.fn (Q.j ≫ Q.p)) _ G.hρ) d.a (m + 2))
        (w.comp G.b g (m + 2)) :=
      projLineCartesianSquare_map_comp d (ProjLineCartesianSquare.id Q) d (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) hw G.hb (m + 2) rfl
    rw [wb] at a1
    exact d.map_unique a1 a2
  have sε := shriek_section_iso_naturality d ht e₂ G G' u ξ (gysin_source_naturality d ht e₂ G G' u v hv ξ hξ) W hW
  have hε := isCartesianOfDegree_shriek_of_section Q G.hσ G.hψ G.y
  have q1 : 𝟙 S' ≫ g = g := Category.id_comp _
  have q2 : g ≫ 𝟙 S = g := Category.comp_id _
  have q3 : 𝟙 S ≫ 𝟙 S = 𝟙 S := Category.comp_id _
  have q4 : 𝟙 S' ≫ 𝟙 S' = 𝟙 S' := Category.comp_id _
  apply (hε.bij g g q2 (m + 2) (m + 2) (add_zero _) x'.L).1
  beta_reduce
  have hγ' := G'.hγ
  have hγ := G.hγ
  calc _ = G'.γ.comp (u.comp _ g m) g (m + 2) q1 (by omega) := DerivedArrowOver.comp_assoc _ _ _ q1 q2 q2 _ _ _
    _ = G'.γ.comp (_ : DerivedArrowOver g m M' G.y.L) g (m + 2) q1 (by omega) := by rw [← sε]
    _ = (G'.γ.comp _ (𝟙 S') 2 q4 (add_zero 2)).comp W g (m + 2) q1 (by omega) :=
        (DerivedArrowOver.comp_assoc _ _ _ q4 q1 q1 _ _ _).symm
    _ = G'.b.comp W g (m + 2) := by rw [hγ']
    _ = w.comp G.b g (m + 2) := st
    _ = w.comp (G.γ.comp _ (𝟙 S) 2 q3 (add_zero 2)) g (m + 2) := by rw [hγ]
    _ = _ := (DerivedArrowOver.comp_assoc _ _ _ q2 q3 q2 _ _ _).symm

end nat

end EtaleCohomologyTheory
