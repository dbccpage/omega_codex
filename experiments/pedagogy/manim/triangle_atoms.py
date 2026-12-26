"""
Manim Animation Templates for Triangle to Everything
=====================================================

Visual proof animations for sections 1.01-1.04.

Run: manim -pql triangle_atoms.py [SceneName]
"""

from manim import *

# =============================================================================
# CONFIGURATION
# =============================================================================


class TriangleConfig:
    """Shared configuration for Triangle to Everything animations."""

    # Colors
    PRIMARY = "#3B82F6"  # Blue
    SECONDARY = "#10B981"  # Green
    ACCENT = "#F59E0B"  # Amber
    DANGER = "#EF4444"  # Red
    MUTED = "#6B7280"  # Gray

    # Triangle colors
    NODE_COLOR = "#FBBF24"  # Yellow nodes
    EDGE_COLOR = "#60A5FA"  # Light blue edges
    FILL_COLOR = "#3B82F680"  # Blue with alpha

    # Text
    FONT = "Inter"

    # Timing
    HOOK_DURATION = 15
    VISUAL_PROOF_DURATION = 45
    MIND_BLOW_DURATION = 30


# =============================================================================
# 1.01 THE FOUNDATIONAL PROBLEM
# =============================================================================


class CircularDefinition(Scene):
    """
    Atom 1.01-A: The circular definition problem.

    Shows: POINT → SPACE → POINT → ???
    Duration: 15 seconds
    """

    def construct(self):
        # Title
        title = Text("The Foundational Problem", font_size=48)
        self.play(Write(title))
        self.wait(0.5)
        self.play(title.animate.to_edge(UP))

        # Circular arrows
        point1 = Text("POINT", font_size=36, color=TriangleConfig.PRIMARY)
        arrow1 = Arrow(ORIGIN, RIGHT * 2, color=WHITE)
        space = Text("SPACE", font_size=36, color=TriangleConfig.SECONDARY)
        arrow2 = Arrow(ORIGIN, RIGHT * 2, color=WHITE)
        point2 = Text("POINT", font_size=36, color=TriangleConfig.PRIMARY)

        chain = VGroup(point1, arrow1, space, arrow2, point2).arrange(RIGHT, buff=0.3)
        chain.move_to(ORIGIN)

        self.play(FadeIn(point1))
        self.wait(0.3)
        self.play(GrowArrow(arrow1), FadeIn(space))
        self.wait(0.3)
        self.play(GrowArrow(arrow2), FadeIn(point2))
        self.wait(0.5)

        # Show it's circular
        question = Text("???", font_size=48, color=TriangleConfig.DANGER)
        question.next_to(point2, RIGHT, buff=0.5)

        curved_arrow = CurvedArrow(
            point2.get_right() + RIGHT * 0.5,
            point1.get_left() + LEFT * 0.5 + UP * 1.5,
            angle=-TAU / 3,
            color=TriangleConfig.DANGER,
        )

        self.play(Write(question), Create(curved_arrow))
        self.wait(0.5)

        # Conclusion
        conclusion = Text("Circular Reasoning", font_size=40, color=TriangleConfig.DANGER)
        conclusion.to_edge(DOWN)
        self.play(Write(conclusion))
        self.wait(1)


class RelationalFlip(Scene):
    """
    Atom 1.01-B: Visual proof - relationships first.

    Shows: Edges appear first, then vertices light up at intersections.
    Duration: 45 seconds
    """

    def construct(self):
        # Title
        title = Text("Relationships First", font_size=42)
        self.play(Write(title))
        self.wait(0.5)
        self.play(title.animate.to_edge(UP))

        # The traditional view (crossed out)
        trad_title = Text("Traditional: Points → Lines", font_size=28, color=TriangleConfig.MUTED)
        trad_title.to_edge(LEFT).shift(UP * 1.5)

        # Three points appear first
        p1 = Dot(LEFT * 2, color=TriangleConfig.NODE_COLOR, radius=0.15)
        p2 = Dot(RIGHT * 2, color=TriangleConfig.NODE_COLOR, radius=0.15)
        p3 = Dot(UP * 2, color=TriangleConfig.NODE_COLOR, radius=0.15)

        self.play(Write(trad_title))
        self.play(FadeIn(p1), FadeIn(p2), FadeIn(p3))
        self.wait(0.3)

        # Lines connect them
        l1 = Line(p1.get_center(), p2.get_center(), color=TriangleConfig.EDGE_COLOR)
        l2 = Line(p2.get_center(), p3.get_center(), color=TriangleConfig.EDGE_COLOR)
        l3 = Line(p3.get_center(), p1.get_center(), color=TriangleConfig.EDGE_COLOR)

        self.play(Create(l1), Create(l2), Create(l3))
        self.wait(0.5)

        # Cross it out
        cross = Cross(VGroup(p1, p2, p3, l1, l2, l3), stroke_color=TriangleConfig.DANGER)
        self.play(Create(cross))
        self.wait(0.5)

        # Fade out traditional
        self.play(FadeOut(VGroup(p1, p2, p3, l1, l2, l3, cross, trad_title)))

        # The relational view
        rel_title = Text("Relational: Edges → Nodes", font_size=28, color=TriangleConfig.SECONDARY)
        rel_title.to_edge(LEFT).shift(UP * 1.5)
        self.play(Write(rel_title))

        # Edges appear first (no endpoints visible)
        e1 = Line(LEFT * 2, RIGHT * 2, color=TriangleConfig.EDGE_COLOR, stroke_width=4)
        e2 = Line(RIGHT * 2, UP * 2, color=TriangleConfig.EDGE_COLOR, stroke_width=4)
        e3 = Line(UP * 2, LEFT * 2, color=TriangleConfig.EDGE_COLOR, stroke_width=4)

        self.play(Create(e1), run_time=0.5)
        self.play(Create(e2), run_time=0.5)
        self.play(Create(e3), run_time=0.5)
        self.wait(0.3)

        # Nodes light up at intersections
        n1 = Dot(LEFT * 2, color=TriangleConfig.NODE_COLOR, radius=0.2)
        n2 = Dot(RIGHT * 2, color=TriangleConfig.NODE_COLOR, radius=0.2)
        n3 = Dot(UP * 2, color=TriangleConfig.NODE_COLOR, radius=0.2)

        self.play(FadeIn(n1, scale=2), FadeIn(n2, scale=2), FadeIn(n3, scale=2), run_time=0.8)

        # Fill triangle
        triangle = Polygon(
            LEFT * 2, RIGHT * 2, UP * 2, fill_color=TriangleConfig.FILL_COLOR, fill_opacity=0.3, stroke_width=0
        )
        self.play(FadeIn(triangle))

        # Label
        label = Text("Nodes are WHERE relationships meet", font_size=24)
        label.to_edge(DOWN)
        self.play(Write(label))
        self.wait(1.5)


# =============================================================================
# 1.02 THE ACT OF DISTINCTION
# =============================================================================


class DistinctionStages(Scene):
    """
    Atom 1.02-B: Visual proof - stages of distinction.

    Shows: Void → 1 node → 2 nodes → Triangle
    Duration: 45 seconds
    """

    def construct(self):
        # Stage 0: Void
        stage0 = Text("STAGE 0: THE VOID", font_size=32)
        stage0.to_edge(UP)
        void_text = Text("(nothing)", font_size=24, color=TriangleConfig.MUTED)

        self.play(Write(stage0))
        self.play(FadeIn(void_text))
        self.wait(1)
        self.play(FadeOut(void_text), FadeOut(stage0))

        # Stage 1: One node
        stage1 = Text("STAGE 1: ONE NODE", font_size=32)
        stage1.to_edge(UP)

        node1 = Dot(ORIGIN, color=TriangleConfig.NODE_COLOR, radius=0.3)
        label1 = Text("Something exists", font_size=24)
        label1.next_to(node1, DOWN, buff=0.5)

        self.play(Write(stage1))
        self.play(FadeIn(node1, scale=0.1), run_time=1)
        self.play(Write(label1))
        self.wait(0.8)

        note1 = Text("But relative to what?", font_size=20, color=TriangleConfig.MUTED)
        note1.next_to(label1, DOWN)
        self.play(Write(note1))
        self.wait(0.5)
        self.play(FadeOut(stage1), FadeOut(label1), FadeOut(note1))

        # Stage 2: Two nodes
        stage2 = Text("STAGE 2: TWO NODES", font_size=32)
        stage2.to_edge(UP)

        node2 = Dot(RIGHT * 2, color=TriangleConfig.NODE_COLOR, radius=0.3)
        edge1 = Line(node1.get_center(), node2.get_center(), color=TriangleConfig.EDGE_COLOR)

        self.play(Write(stage2))
        self.play(node1.animate.move_to(LEFT * 2))
        self.play(FadeIn(node2, scale=0.1), Create(edge1))

        label2 = Text("Self and Other", font_size=24)
        label2.to_edge(DOWN).shift(UP)
        note2 = Text("Still no structure", font_size=20, color=TriangleConfig.MUTED)
        note2.next_to(label2, DOWN)

        self.play(Write(label2), Write(note2))
        self.wait(0.8)
        self.play(FadeOut(stage2), FadeOut(label2), FadeOut(note2))

        # Stage 3: Triangle
        stage3 = Text("STAGE 3: THE TRIANGLE", font_size=32, color=TriangleConfig.SECONDARY)
        stage3.to_edge(UP)

        node3 = Dot(UP * 2, color=TriangleConfig.NODE_COLOR, radius=0.3)
        edge2 = Line(node2.get_center(), node3.get_center(), color=TriangleConfig.EDGE_COLOR)
        edge3 = Line(node3.get_center(), node1.get_center(), color=TriangleConfig.EDGE_COLOR)

        self.play(Write(stage3))
        self.play(FadeIn(node3, scale=0.1), Create(edge2), Create(edge3))

        # Fill and show inside
        triangle = Polygon(
            node1.get_center(),
            node2.get_center(),
            node3.get_center(),
            fill_color=TriangleConfig.FILL_COLOR,
            fill_opacity=0.4,
            stroke_width=0,
        )
        inside_dot = Dot(ORIGIN + UP * 0.5, color=WHITE, radius=0.1)
        inside_label = Text("INSIDE", font_size=18, color=WHITE)
        inside_label.next_to(inside_dot, DOWN, buff=0.1)

        self.play(FadeIn(triangle))
        self.play(FadeIn(inside_dot), Write(inside_label))

        # Show orientation
        arrow = CurvedArrow(
            node1.get_center() + RIGHT * 0.3 + UP * 0.3,
            node2.get_center() + LEFT * 0.3 + UP * 0.3,
            angle=-TAU / 6,
            color=TriangleConfig.ACCENT,
        )
        cw_label = Text("CW", font_size=18, color=TriangleConfig.ACCENT)
        cw_label.next_to(arrow, UP, buff=0.1)

        self.play(Create(arrow), Write(cw_label))

        # Final label
        final = Text("Structure emerges", font_size=28, color=TriangleConfig.SECONDARY)
        final.to_edge(DOWN)
        self.play(Write(final))
        self.wait(1.5)


# =============================================================================
# 1.03 THE TRIANGLE AS PRIMITIVE
# =============================================================================


class TriangleInequality(Scene):
    """
    Atom 1.03-B: Visual proof - triangle inequality constraint.

    Shows: Given edges 3 and 4, third edge must be between 1 and 7.
    Duration: 45 seconds
    """

    def construct(self):
        title = Text("The Triangle Inequality", font_size=42)
        self.play(Write(title))
        self.wait(0.5)
        self.play(title.animate.to_edge(UP))

        # Fixed edges
        A = LEFT * 3 + DOWN
        B = RIGHT * 0 + DOWN

        edge_AB = Line(A, B, color=TriangleConfig.PRIMARY, stroke_width=5)
        label_AB = Text("3", font_size=28, color=TriangleConfig.PRIMARY)
        label_AB.next_to(edge_AB, DOWN)

        self.play(Create(edge_AB), Write(label_AB))

        # Point B to C, fixed at 4
        C_min = B + UP * 0.5 + RIGHT * 0.5  # Small angle
        C_right = B + UP * 3 + RIGHT * 2  # Right triangle
        C_flat = B + RIGHT * 4  # Flat

        # Show valid range
        info = Text("Edge AB = 3, Edge BC = 4", font_size=24)
        info.to_edge(LEFT).shift(UP * 2)
        question = Text("What can AC be?", font_size=24, color=TriangleConfig.ACCENT)
        question.next_to(info, DOWN)

        self.play(Write(info), Write(question))

        # Animate through valid configurations
        C = C_min
        node_A = Dot(A, color=TriangleConfig.NODE_COLOR, radius=0.15)
        node_B = Dot(B, color=TriangleConfig.NODE_COLOR, radius=0.15)
        node_C = Dot(C, color=TriangleConfig.NODE_COLOR, radius=0.15)

        edge_BC = Line(B, C, color=TriangleConfig.SECONDARY, stroke_width=5)
        edge_AC = Line(A, C, color=TriangleConfig.ACCENT, stroke_width=5)

        label_BC = Text("4", font_size=24, color=TriangleConfig.SECONDARY)
        label_AC = Text("~1", font_size=24, color=TriangleConfig.ACCENT)

        self.play(FadeIn(node_A), FadeIn(node_B), FadeIn(node_C), Create(edge_BC), Create(edge_AC))

        # Morph to right triangle
        C_new = C_right
        self.play(
            node_C.animate.move_to(C_new),
            edge_BC.animate.put_start_and_end_on(B, C_new),
            edge_AC.animate.put_start_and_end_on(A, C_new),
            run_time=1,
        )

        valid = Text("AC = 5 ✓", font_size=28, color=TriangleConfig.SECONDARY)
        valid.to_edge(RIGHT).shift(UP)
        self.play(Write(valid))
        self.wait(0.5)
        self.play(FadeOut(valid))

        # Morph to flat
        C_new = C_flat
        self.play(
            node_C.animate.move_to(C_new),
            edge_BC.animate.put_start_and_end_on(B, C_new),
            edge_AC.animate.put_start_and_end_on(A, C_new),
            run_time=1,
        )

        flat = Text("AC = 7 (flat) ✓", font_size=28, color=TriangleConfig.ACCENT)
        flat.to_edge(RIGHT).shift(UP)
        self.play(Write(flat))
        self.wait(0.5)
        self.play(FadeOut(flat))

        # Try impossible
        C_impossible = B + RIGHT * 10
        impossible = Text("AC = 100?", font_size=28, color=TriangleConfig.DANGER)
        impossible.to_edge(RIGHT).shift(UP)

        self.play(Write(impossible))

        # Show it can't reach
        dashed = DashedLine(A, C_impossible, color=TriangleConfig.DANGER)
        x_mark = Text("✗ IMPOSSIBLE", font_size=32, color=TriangleConfig.DANGER)
        x_mark.move_to(ORIGIN + UP * 2)

        self.play(Create(dashed))
        self.play(Write(x_mark))
        self.wait(0.5)

        # Formula
        formula = MathTex(r"|a - b| < c < a + b", font_size=36)
        formula.to_edge(DOWN)
        result = MathTex(r"1 < c < 7", font_size=36, color=TriangleConfig.SECONDARY)
        result.next_to(formula, DOWN)

        self.play(Write(formula))
        self.play(Write(result))
        self.wait(1.5)


# =============================================================================
# 1.04 CLOSURE AND CIRCUITS
# =============================================================================


class PathVsCircuit(Scene):
    """
    Atom 1.04-B: Visual proof - path vs circuit.

    Shows: Open path, then closes into circuit, physics emerges.
    Duration: 45 seconds
    """

    def construct(self):
        title = Text("Path vs Circuit", font_size=42)
        self.play(Write(title))
        self.wait(0.5)
        self.play(title.animate.to_edge(UP))

        # PATH
        path_label = Text("PATH (open)", font_size=28)
        path_label.shift(LEFT * 3 + UP * 2)

        A = LEFT * 4
        B = LEFT * 1
        C = RIGHT * 2

        path_nodes = VGroup(
            Dot(A, color=TriangleConfig.NODE_COLOR, radius=0.2),
            Dot(B, color=TriangleConfig.NODE_COLOR, radius=0.2),
            Dot(C, color=TriangleConfig.NODE_COLOR, radius=0.2),
        )
        path_edges = VGroup(
            Arrow(A, B, color=TriangleConfig.EDGE_COLOR, buff=0.2),
            Arrow(B, C, color=TriangleConfig.EDGE_COLOR, buff=0.2),
        )
        path_labels = VGroup(
            Text("A", font_size=20).next_to(A, DOWN),
            Text("B", font_size=20).next_to(B, DOWN),
            Text("C", font_size=20).next_to(C, DOWN),
        )

        self.play(Write(path_label))
        self.play(FadeIn(path_nodes), Create(path_edges), Write(path_labels))

        endpoint_note = Text("Has endpoints", font_size=20, color=TriangleConfig.MUTED)
        endpoint_note.next_to(path_label, DOWN)
        self.play(Write(endpoint_note))
        self.wait(1)

        # CIRCUIT
        self.play(
            path_label.animate.set_opacity(0.3),
            endpoint_note.animate.set_opacity(0.3),
            path_nodes.animate.set_opacity(0.3),
            path_edges.animate.set_opacity(0.3),
            path_labels.animate.set_opacity(0.3),
        )

        circuit_label = Text("CIRCUIT (closed)", font_size=28, color=TriangleConfig.SECONDARY)
        circuit_label.shift(RIGHT * 2 + UP * 2)

        # Triangle circuit
        T_A = RIGHT * 1 + DOWN * 1
        T_B = RIGHT * 4 + DOWN * 1
        T_C = RIGHT * 2.5 + UP * 1

        circuit_nodes = VGroup(
            Dot(T_A, color=TriangleConfig.NODE_COLOR, radius=0.2),
            Dot(T_B, color=TriangleConfig.NODE_COLOR, radius=0.2),
            Dot(T_C, color=TriangleConfig.NODE_COLOR, radius=0.2),
        )
        circuit_edges = VGroup(
            Arrow(T_A, T_B, color=TriangleConfig.EDGE_COLOR, buff=0.2),
            Arrow(T_B, T_C, color=TriangleConfig.EDGE_COLOR, buff=0.2),
            Arrow(T_C, T_A, color=TriangleConfig.EDGE_COLOR, buff=0.2),  # CLOSES THE LOOP
        )
        circuit_labels = VGroup(
            Text("A", font_size=20).next_to(T_A, DOWN),
            Text("B", font_size=20).next_to(T_B, DOWN),
            Text("C", font_size=20).next_to(T_C, UP),
        )

        self.play(Write(circuit_label))
        self.play(FadeIn(circuit_nodes), Write(circuit_labels))
        self.play(Create(circuit_edges[0]))
        self.play(Create(circuit_edges[1]))
        self.play(Create(circuit_edges[2]))  # The closing edge

        returns = Text("Returns to start!", font_size=20, color=TriangleConfig.SECONDARY)
        returns.next_to(circuit_label, DOWN)
        self.play(Write(returns))
        self.wait(0.5)

        # Physics emerges
        physics_box = VGroup(
            Text("PHYSICS EMERGES:", font_size=24, color=TriangleConfig.ACCENT),
            Text("• Conservation", font_size=20),
            Text("• Gauge invariance", font_size=20),
            Text("• Topology", font_size=20),
        ).arrange(DOWN, aligned_edge=LEFT)
        physics_box.to_edge(DOWN).shift(LEFT * 2)

        self.play(Write(physics_box), run_time=2)

        # Highlight the triangle
        triangle_fill = Polygon(T_A, T_B, T_C, fill_color=TriangleConfig.FILL_COLOR, fill_opacity=0.5, stroke_width=0)
        self.play(FadeIn(triangle_fill))

        minimal = Text("The FIRST closed loop", font_size=28, color=TriangleConfig.SECONDARY)
        minimal.to_edge(DOWN).shift(RIGHT * 2)
        self.play(Write(minimal))
        self.wait(1.5)


# =============================================================================
# THUMBNAIL SCENES
# =============================================================================


class Thumbnail_1_01(Scene):
    """Thumbnail for 1.01: Circular definition."""

    def construct(self):
        # Big question
        q = Text("POINT → SPACE → ???", font_size=64, color=WHITE)
        self.add(q)

        # Circular arrow
        circle = Circle(radius=2, color=TriangleConfig.DANGER, stroke_width=8)
        circle.shift(DOWN * 0.5)
        self.add(circle)


class Thumbnail_Triangle(Scene):
    """Generic triangle thumbnail."""

    def construct(self):
        triangle = Polygon(
            LEFT * 2.5 + DOWN * 1.5,
            RIGHT * 2.5 + DOWN * 1.5,
            UP * 2,
            fill_color=TriangleConfig.FILL_COLOR,
            fill_opacity=0.8,
            stroke_color=TriangleConfig.EDGE_COLOR,
            stroke_width=8,
        )

        nodes = VGroup(
            Dot(LEFT * 2.5 + DOWN * 1.5, color=TriangleConfig.NODE_COLOR, radius=0.3),
            Dot(RIGHT * 2.5 + DOWN * 1.5, color=TriangleConfig.NODE_COLOR, radius=0.3),
            Dot(UP * 2, color=TriangleConfig.NODE_COLOR, radius=0.3),
        )

        title = Text("TRIANGLE\nTO\nEVERYTHING", font_size=48, color=WHITE)
        title.move_to(ORIGIN)

        self.add(triangle, nodes, title)


# =============================================================================
# RUN INSTRUCTIONS
# =============================================================================

if __name__ == "__main__":
    print("""
    Triangle to Everything - Manim Animations
    ==========================================

    Run individual scenes:
        manim -pql triangle_atoms.py CircularDefinition
        manim -pql triangle_atoms.py RelationalFlip
        manim -pql triangle_atoms.py DistinctionStages
        manim -pql triangle_atoms.py TriangleInequality
        manim -pql triangle_atoms.py PathVsCircuit

    Render all at once:
        manim -pql triangle_atoms.py

    For production (high quality):
        manim -pqh triangle_atoms.py CircularDefinition

    For vertical (TikTok/Reels):
        manim -pql --resolution 1080,1920 triangle_atoms.py CircularDefinition
    """)
